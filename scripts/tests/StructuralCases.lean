import Blaster
open Lean Elab Tactic Meta
namespace CaseChecks

def pairs : List Nat → List Nat → List Nat
  | x :: xs, y :: ys => (x + y) :: pairs xs ys
  | _, _ => []

-- This lemma uses a different recursive definition than the official tests.
theorem self (xs ys : List Nat) : (pairs xs ys).length = (pairs ys xs).length := by
  induction xs generalizing ys <;> blaster
#print axioms self

-- A constructor plan can solve the nil branch but must reject this false
-- cons case, restoring the exact original unassigned goal on failure.
elab "check_rejection" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← g.getType
  if ← Blaster.Structural.proveCase g then throwError "accepted false constructor case"
  if (← g.isAssigned) || (← getMainGoal) != g || !(← isDefEq t (← g.getType)) then
    throwError "failed constructor search changed the goal"
  throwError "negative control rejected"

/-- error: negative control rejected -/
#guard_msgs in
example (xs ys : List Nat) : pairs xs ys = [] := by
  induction xs generalizing ys
  case nil => cases ys <;> rfl
  case cons => check_rejection
end CaseChecks
