import Blaster.StateMachine

open Lean Elab Command

namespace Test.CheckTrace

/- This is deliberately a small data language. Never elaborate arbitrary solver
   output as Lean code. Accept only Nat literals and fully applied, qualified
   constructors, and require a canonical round trip modulo whitespace. -/
inductive Value where
  | num (n : Nat)
  | ctor (name : Name) (args : List Value)
  deriving Inhabited

partial def Value.render : Value → String
  | .num n => toString n
  | .ctor n [] => n.toString
  | .ctor n args => "(" ++ String.intercalate " " (n.toString :: args.map render) ++ ")"

private def parseValue (env : Environment) (fuel : Nat) (tokens : List String) :
    Except String (Value × List String) := do
  let fuel + 1 := fuel | throw "constructor nesting too deep"
  let token :: rest := tokens | throw "missing value"
  if let some n := token.toNat? then return (.num n, rest)
  let grouped := token == "("
  let name :: tail := (if grouped then rest else tokens) | throw "missing constructor"
  unless name.toList.all (fun c => c.isAlphanum || c == '.' || c == '_') do
    throw "invalid constructor name"
  let some (.ctorInfo info) := env.find? name.toName | throw s!"expected constructor, got {name}"
  if info.numParams != 0 || info.numFields > tokens.length then throw "unsupported field count"
  let mut args := #[]
  let mut tail := tail
  for _ in [:info.numFields] do
    let (a, ts) ← parseValue env fuel tail
    args := args.push a
    tail := ts
  if grouped then
    unless tail.head? == some ")" do throw "missing closing parenthesis"
    tail := tail.drop 1
  return (.ctor info.name args.toList, tail)

def readValue (env : Environment) (text : String) : Except String String := do
  let ws (s : String) := (s.split Char.isWhitespace).filter (· != "")
  let tokens := ws ((text.replace "(" " ( ").replace ")" " ) ")
  let (value, []) ← parseValue env 32 tokens | throw "trailing witness data"
  unless ws value.render == ws text do throw "invalid witness formatting"
  return value.render

abbrev Entry := MessageSeverity × String

private def expect (msgs : List Entry) (level : MessageSeverity) (text : String) :
    Except String (List Entry) := do
  let (sev, msg) :: rest := msgs | throw s!"missing {text}"
  unless sev == level && msg == text do throw s!"expected {text}, got {msg}"
  return rest

/-- Turn the actual trace into a proposition. Missing input coordinates
    (eliminated by optimization) must work for every constructor of the input
    type. States are recomputed by the original Lean transition function. -/
def obligation (env : Environment) (machine input : Name) (depth : Nat) (step : Bool)
    (msgs : List Entry) : Except String (String × List Entry) := do
  let some (.inductInfo ty) := env.find? input | throw "expected a finite input type"
  unless !ty.ctors.isEmpty && ty.numIndices == 0 && ty.numParams == 0 do
    throw "cannot quantify a missing input over this type"
  for c in ty.ctors do
    let some (.ctorInfo ctor) := env.find? c | throw "unknown input constructor"
    unless ctor.numFields == 0 do throw "expected an enumeration of inputs"
  let mut rest := msgs
  let mut values := []
  let level := if step then MessageSeverity.information else .error
  for _ in [:msgs.length] do
    let (sev, msg) :: more := rest | break
    unless msg.startsWith "- " do break
    let [key, text] := (msg.drop 2).splitOn "»: " | throw "malformed coordinate"
    let pre := "«" ++ machine.toString ++ "."
    unless sev == level && key.startsWith pre do throw "wrong machine or severity"
    let k := key.drop pre.length
    if values.any (fun p : String × String => p.1 == k) then throw "duplicate coordinate"
    values := (k, ← readValue env text) :: values
    rest := more
  if values.isEmpty then throw "missing witness"
  let atKey (k : String) := values.lookup k
  let mut binders := ""
  let mut cases := ""
  let mut lets := ""
  let mut facts := #[]
  let mut used := 0
  for i in [:depth+1] do
    let mut x := s!"u{i}"
    if let some v := atKey s!"input@{i}" then
      x := v
      used := used + 1
    else
      binders := binders ++ s!" (u{i} : {input})"
      cases := cases ++ s!"cases u{i} <;> "
    let mut s := if i == 0 then s!"{machine}.init {x}" else s!"{machine}.next {x} s{i-1}"
    if let some shown := atKey s!"state@{i}" then
      used := used + 1
      if i == 0 && step then s := shown
      else facts := facts.push s!"s{i} = {shown}"
    else if i == 0 && step then throw "missing induction state"
    lets := lets ++ s!"let s{i} := {s}; "
    facts := facts.push s!"{machine}.assumptions {x} s{i}"
    let neg := if i == depth then "¬ " else ""
    facts := facts.push s!"{neg}{machine}.invariants {x} s{i}"
  unless used == values.length do throw "unexpected coordinate"
  let prop := lets ++ String.intercalate " ∧ " facts.toList
  return (s!"{binders} : {prop} := by {cases}simp only [{machine}] <;> decide +kernel", rest)

private def checkMessages (env : Environment) (machine input : Name) (steps : Nat)
    (base : Nat) (msgs : List Entry) : Except String (Array String) := do
  let mut rest := msgs
  let mut proofs := #[]
  for i in [:steps] do
    rest ← expect rest .information s!"⚠️ Induction failed at Depth {i+1}"
    rest ← expect rest .information "Counterexample to Induction:"
    let (proof, more) ← obligation env machine input (i+1) true rest
    proofs := proofs.push proof
    rest := more
  if base != 0 then
    rest ← expect rest .error "❌ Falsified"
    let depth := base
    rest ← expect rest .error s!"Counterexample detected at Depth {depth}:"
    let (proof, more) ← obligation env machine input depth false rest
    proofs := proofs.push proof
    rest := more
  else
    rest ← expect rest .warning s!"⚠️ Failed to establish induction up to Depth {steps}"
  unless rest.isEmpty do throw "unexpected messages after trace"
  return proofs

/-- Validate every model returned by the wrapped command, including all
    intermediate failed induction steps. `steps` counts those steps. `base` gives
    the failing base depth or zero for exhaustion without a base failure.
    A non-base trace must supply its initial state. A base trace must start at
    `init`. Only the two finite input enumerations of these tests are needed. -/
elab "#guard_trace " label:ident machine:ident input:ident &"steps" n:num &"base" b:num " in " cmd:command : command => do
  if n.getNat == 0 && b.getNat == 0 then throwError "expected a counterexample"
  let initial ← modifyGet fun st => ((st.messages, st.snapshotTasks), {st with messages := {}, snapshotTasks := #[]})
  let msgs ← try
    withReader ({ · with snap? := none }) do elabCommandTopLevel cmd
    pure ((← get).messages ++
      (← get).snapshotTasks.foldl (· ++ ·.get.getAll.foldl (· ++ ·.diagnostics.msgLog) {}) {})
  finally
    modify fun st => { st with messages := initial.1, snapshotTasks := initial.2 }
  let mut entries := #[]
  for msg in msgs.toList do
    unless msg.isSilent do entries := entries.push (msg.severity, (← msg.data.toString).trim)
  let env ← getEnv
  let proofs ← ofExcept <| checkMessages env machine.getId input.getId n.getNat b.getNat entries.toList
  for proof in proofs, i in [:proofs.size] do
    let name := label.getId.appendAfter s!"_{i+1}"
    let proof := s!"theorem {name}{proof}"
    let stx ← ofExcept <| Parser.runParserCategory env `command proof
    elabCommand stx

end Test.CheckTrace
