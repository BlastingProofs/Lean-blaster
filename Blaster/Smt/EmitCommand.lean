import Lean
import Blaster.Optimize.Env

open Blaster.Optimize

namespace Blaster.Smt

/-- Use balanced decimal divisions for large SMT numerals. Each pair
    stores a power of ten and its exponent. The low part occupies exactly
    that many digits, including zeroes between nonzero blocks. -/
def renderNumeral (n : Nat) : String := Id.run do
  let mut base : Nat := 10 ^ 18
  if n < base then return toString n
  let mut width := 18
  let mut powers := []
  while base ≤ n do
    powers := (base, width) :: powers
    base := base * base
    width := width * 2
  return render powers n
where
  render : List (Nat × Nat) → Nat → String
    | [], x => toString x
    | (base, width) :: rest, x =>
      if x < base then render rest x else
        let hi := render rest (x / base)
        let lo := render rest (x % base)
        hi.pushn '0' (width - lo.length) ++ lo

private structure Output where
  parts : IO.Ref (Array String)

private def Output.putStr (out : Output) (text : String) : IO Unit :=
  out.parts.modify (·.push text)

private def Output.putStrLn (out : Output) (line : String) : IO Unit :=
  out.putStr (line ++ "\n")

private abbrev EmitM := ReaderT Output TranslateEnvT

def updateSymbolCache (s : SmtSymbol) (rep : String) : TranslateEnvT Unit := do
  modify (fun env => { env with smtEnv.symbolStrCache :=
                                env.smtEnv.symbolStrCache.insert s rep })

@[always_inline, inline]
def withSymbolCache (s : SmtSymbol) : TranslateEnvT String := do
  match (← get).smtEnv.symbolStrCache.get? s with
  | some rep => return rep
  | none =>
     let rep := s.toString
     updateSymbolCache s rep
     return rep


def SmtSymbol.emit (s : SmtSymbol) : EmitM Unit := do
  let h ← read
  h.putStr (← withSymbolCache s)

/-- Keel's interactive validator treats some generated sort names as reserved.
Encode the declared sort and its typed references consistently. Including the
encoding prefix in the input set keeps the map injective. -/
private def SmtSymbol.emitSortName (s : SmtSymbol) : EmitM Unit := do
  let h ← read
  let spelling ← withSymbolCache s
  let name :=
    if spelling.startsWith "|" && spelling.endsWith "|" then
      (spelling.drop 1).dropRight 1
    else
      spelling
  let marker := "blasterSort"
  if name.startsWith "@" || name.contains '.' || name.startsWith marker then
    let digits := "0123456789abcdef".toList.toArray
    let bytes := name.toUTF8.data.toList
    let encoded := bytes.flatMap fun byte =>
      [digits[byte.toNat / 16]!, digits[byte.toNat % 16]!]
    h.putStr (marker ++ String.mk encoded)
    return
  h.putStr spelling

def SmtIndex.emit (si : SmtIndex) : EmitM Unit := do
  let h ← read
  match si with
  | .NumeralIndex n => h.putStr s!"{n}"
  | .SymbolIndex s => s.emit

partial def SortExpr.emit (e : SortExpr) : EmitM Unit := do
  let h ← read
  match e with
  | .SymbolSort nm => nm.emitSortName
  | .IndexSort nm ps =>
       h.putStr "(_"
       nm.emitSortName
       Array.forM
        (λ a => do
         h.putStr " "
         a.emit) ps
       h.putStr ")"
  | .ParamSort nm ps =>
       h.putStr "("
       nm.emitSortName
       Array.forM
        (λ a => do
         h.putStr " "
         a.emit) ps
       h.putStr ")"

def SortedVars.emit (sv : SortedVars) : EmitM Unit := do
  let h ← read
  Array.forM
    (λ a => do
        h.putStr "("
        a.1.emit
        h.putStr " "
        a.2.emit
        h.putStr ")"
    ) sv

def SmtQualifiedIdent.emit (id : SmtQualifiedIdent) : EmitM Unit := do
  match id with
  | .SimpleIdent nm => nm.emit
  | .QualifiedIdent nm t =>
       let h ← read
       h.putStr "(as "
       nm.emit
       h.putStr " "
       t.emit
       h.putStr ")"


mutual
partial def ArraySmtTerm.emit (terms : Array SmtTerm) : EmitM Unit := do
   let h ← read
   Array.forM
     (λ a => do
       h.putStr " "
       a.emit
     ) terms

partial def SmtAttribute.emit (a : SmtAttribute) : EmitM Unit := do
  let h ← read
  match a with
  | .Named n =>
        h.putStr ":named "
        n.emit
  | .Pattern p =>
        h.putStr ":pattern ("
        ArraySmtTerm.emit p
        h.putStr ")"
  | .Qid n =>
         h.putStr ":qid "
         n.emit

partial def SmtTerm.emit (e : SmtTerm) : EmitM Unit := do
   let h ← read
   match e with
   | .NumTerm v => h.putStr (renderNumeral v)
   | .BoolTerm b => if b then h.putStr "true" else h.putStr "false"
   | .DecTerm v
   | .BinTerm v
   | .HexTerm v
   | .StrTerm v => h.putStr v
   | .SmtIdent nm => nm.emit
   | .AppTerm m args =>
       let bline := if isIteApp m then ")\n" else ")"
       h.putStr "("
       m.emit
       ArraySmtTerm.emit args
       h.putStr bline
   | .LetTerm bs body =>
       h.putStr "(let ("
       Array.forM
         (λ a => do
            h.putStr "("
            a.1.emit
            h.putStr " "
            a.2.emit
            h.putStr ")"
         ) bs
       h.putStr ") "
       body.emit
       h.putStr ")\n"
   | .ForallTerm bs body =>
        h.putStr "(forall ("
        bs.emit
        h.putStr ")\n "
        body.emit
        h.putStr ")\n"
   | .ExistsTerm bs body =>
        h.putStr "(exists ("
        bs.emit
        h.putStr ")\n "
        body.emit
        h.putStr ")\n"
   | .LambdaTerm bs body =>
        h.putStr "(lambda ("
        bs.emit
        h.putStr ")\n "
        body.emit
        h.putStr ")\n"
   | .AnnotatedTerm t annot =>
       h.putStr "(!"
       t.emit
       h.putStr " "
       Array.forM
         (λ a => do
           h.putStr " "
           a.emit
         ) annot
       h.putStr ")\n"
end


def SmtSelector.emit (s : SmtSelector) : EmitM Unit := do
  let h ← read
  h.putStr "("
  s.1.emit
  h.putStr " "
  s.2.emit
  h.putStr ")"


def SmtConstructorDecl.emit (decl : SmtConstructorDecl) : EmitM Unit := do
  let h ← read
  h.putStr "("
  decl.1.emit
  h.putStr " "
  selectorsEmit h decl.2
  h.putStr ")\n"

  where
    selectorsEmit (h : Output) (sels : Option (Array SmtSelector)) : EmitM Unit := do
     match sels with
     | none => pure ()
     | some sel =>
         Array.forM
           (λ a => do
             h.putStr " "
             a.emit
           ) sel

def SmtDatatypeDecl.emit (d : SmtDatatypeDecl) : EmitM Unit := do
  let h ← read
  match d.params with
  | none => ctorsEmit h d.ctors
  | some args =>
      h.putStr "(par ("
      Array.forM
        (λ a => do
          h.putStr " "
          a.emitSortName
        ) args
      h.putStr ") "
      ctorsEmit h d.ctors
      h.putStr ")"

  where
    ctorsEmit (h : Output) (ctors : Array SmtConstructorDecl) : EmitM Unit := do
      h.putStr "("
      Array.forM
        (λ d => do
           h.putStr " "
           d.emit
        ) ctors
      h.putStr ")"

def SmtSortDecl.emit (d : SmtSortDecl) : EmitM Unit := do
  let h ← read
  h.putStr "("
  d.name.emitSortName
  h.putStr s!" {d.arity})"


def SmtFunDecl.emit (d : SmtFunDecl) : EmitM Unit := do
  let h ← read
  h.putStr "("
  d.name.emit
  h.putStr " ("
  d.params.emit
  h.putStr ") "
  d.ret.emit
  h.putStr ")"


/-- Serialize one command with the same spelling used by the solver stream. -/
def SmtCommand.render (c : SmtCommand) : TranslateEnvT String := do
  let parts ← IO.mkRef (#[] : Array String)
  let out : Output := ⟨parts⟩
  emitAux out c |>.run out
  return String.join (← parts.get).toList

 where
   sortArgsEmit (h : Output) (nargs : Option (Array SmtSymbol)) : EmitM Unit := do
     match nargs with
     | none => h.putStr "()"
     | some args =>
         h.putStr "("
         Array.forM
           (λ s => do
             h.putStr " "
             s.emitSortName
           ) args
         h.putStr ")"

   emitAux (h : Output) (c : SmtCommand) : EmitM Unit := do
     match c with
     | .assertTerm t =>
          h.putStr "(assert "
          t.emit
          h.putStr ")\n"
     | .checkSat => h.putStrLn "(check-sat)"
     | .checkSatAssuming args =>
          h.putStr "(check-sat-assuming ("
          ArraySmtTerm.emit args
          h.putStr "))\n"
     | .declareConst nm t =>
          h.putStr "(declare-const "
          nm.emit
          h.putStr " "
          t.emit
          h.putStr ")\n"
     | .declareDataType nm decl =>
          h.putStr "(declare-datatype "
          nm.emitSortName
          h.putStr " "
          decl.emit
          h.putStr ")\n"
     | .declareMutualDataTypes nm decl =>
          h.putStr "(declare-datatypes ("
          Array.forM
            (λ d => do
              h.putStr " "
              d.emit
            ) nm
          h.putStr ")\n ("
          Array.forM
            (λ d => do
              h.putStr " "
              d.emit
              h.putStr "\n"
            ) decl
          h.putStr "))\n"
     | .declareFun nm args rt =>
          h.putStr "(declare-fun "
          nm.emit
          h.putStr " ("
          Array.forM
            (λ a => do
              h.putStr " "
              a.emit
            ) args
          h.putStr ") "
          rt.emit
          h.putStr ")\n"
     | .defineFun isRec nm nargs rt body =>
          let defstr := if isRec then "(define-fun-rec " else "(define-fun "
          h.putStr defstr
          nm.emit
          h.putStr " ("
          nargs.emit
          h.putStr ") "
          rt.emit
          h.putStr " "
          body.emit
          h.putStr ")\n"
     | .defineFunsRec decls bodies =>
          h.putStr "(define-funs-rec ("
          Array.forM
            (λ d => do
               h.putStr "\n"
               d.emit
            ) decls
          h.putStr ")\n ("
          Array.forM
            (λ b => do
              h.putStr "\n"
              b.emit
            ) bodies
          h.putStr ")\n)\n"
     | .declareSort nm arity =>
          h.putStr "(declare-sort "
          nm.emitSortName
          h.putStr " "
          h.putStr s!"{arity}"
          h.putStr ")\n"
     | .defineSort nm nargs body =>
          h.putStr "(define-sort "
          nm.emitSortName
          sortArgsEmit h nargs
          h.putStr " "
          body.emit
          h.putStr ")\n"
     | .exitSmt => h.putStr "(exit)\n"
     | .getModel => h.putStr "(get-model)\n"
     | .getProof => h.putStr "(get-proof)\n"
     | .evalTerm t =>
          h.putStr "(eval "
          t.emit
          h.putStr ")\n"
     | .setLogic l =>
          h.putStr "(set-logic "
          h.putStr l
          h.putStr ")\n"
     | .setOption opt v =>
          h.putStr "(set-option "
          h.putStr opt
          h.putStr " "
          h.putStr v
          h.putStr ")\n"

end Blaster.Smt
