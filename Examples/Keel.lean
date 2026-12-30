import Blaster

namespace Examples.Keel

set_option warningAsError true

/-- info: ✅ Expected Undetermined -/
#guard_msgs in
#blaster (solver: keel) (only-optimize: 1) (solve-result: 2)
  [∀ (x y : Int), x ≤ y → x - 1 < y]

/-- info: ✅ Valid -/
#guard_msgs in
#blaster (solver: keel) (timeout: 5) [∀ (x y : Int), x ≤ y → x - 1 < y]

/--
info: ✅ Expected Falsified
---
info: Counterexample:
---
info:  - x: (- 17)
-/
#guard_msgs in
#blaster (solver: keel) (timeout: 5) (solve-result: 1) [∀ (x : Int), x ≠ -17]

axiom wrap : Int → Int

@[blaster (noRestart := true)]
axiom wrap_eq (x : Int) : wrap x = x

set_option warn.sorry false in
example (x y : Int) (h : wrap x ≤ y) : x - 1 < y := by
  blaster (solver: keel) (timeout: 5)

open Blaster.StateMachine

instance counter : StateMachine Bool Nat where
  init _ := 0
  next reset n := if reset then 0 else if n < 3 then n + 1 else n
  assumptions _ _ := True
  invariants _ n := n ≤ 3

/-- info: ✅ No counterexample up to Depth 4 -/
#guard_msgs in
#bmc (solver: keel) (timeout: 5) (max-depth: 4) [counter]

/-- info: ✅ Valid -/
#guard_msgs in
#kind (solver: keel) (timeout: 5) (max-depth: 1) (gen-cex: 0) [counter]

-- Exercise scopes, assumptions and quoted values through the same session
-- transport as the Lean commands above.
#eval do
  let session ← Blaster.Smt.spawnSolverSession .keel
  let closed ← IO.mkRef false
  try
    let exchanges := #[
      ("(set-option :print-success true)", "success"),
      ("(set-option :produce-models true)", "success"),
      ("(set-option :timeout 5000)", "success"),
      ("(declare-const x Int)", "success"),
      ("(assert (> x 0))", "success"),
      ("(check-sat-assuming ((= x 2)))", "sat"),
      ("(push 1)", "success"),
      ("(assert (= x 3))", "success"),
      ("(check-sat-assuming ((= x 2)))", "unsat"),
      ("(check-sat-assuming ((= x 3)))", "sat"),
      ("(get-value (x))", "((x 3))"),
      ("(pop 1)", "success"),
      ("(check-sat-assuming ((= x 2)))", "sat"),
      ("(get-value (x))", "((x 2))"),
      ("(declare-const s String)", "success"),
      ("(assert (= s \"a (b) \"\"c\"\"\"))", "success"),
      ("(check-sat)", "sat"),
      ("(get-value (s))", "((s \"a (b) \"\"c\"\"\"))")]
    for (command, expected) in exchanges do
      session.send (command ++ "\n")
      let actual := (← Blaster.Smt.readSmtResponse session.readLine).trim
      unless actual == expected do
        throw <| IO.userError s!"Expected {expected} for {command}, got {actual}"
    session.send "(exit)\n"
    let code ← session.wait
    closed.set true
    unless code == 0 do throw <| IO.userError s!"Keel exited with code {code}"
  finally
    unless ← closed.get do session.abort

end Examples.Keel
