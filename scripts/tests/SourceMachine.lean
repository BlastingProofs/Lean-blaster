import Lean
import Blaster.StateMachine

open Blaster.StateMachine

namespace SourceMachine

inductive Request where
  | Idle : Request
  | Reset : Request

structure Input where
  request : Request
  initState : Nat

instance counterInit : StateMachine Input Nat where
  init i := i.initState
  next i s :=
    match i.request with
    | .Reset => 0
    | _ => if s < 3 then s + 1
           else s

  assumptions i _ := i.initState ≤ 2 ∧ i.request ≠ .Reset

  invariants _ s :=
    s ≤ 3


-- These restrictions apply to actual inputs. They do not assert that
-- all values of the input type satisfy the restrictions.
theorem initial (i : Input) (h : counterInit.assumptions i (counterInit.init i)) :
    counterInit.invariants i (counterInit.init i) :=
  Nat.le_trans h.1 (by decide : 2 ≤ 3)

theorem step (i j : Input) (s : Nat) :
    counterInit.invariants j s → counterInit.invariants i (counterInit.next i s) := by
  cases i with
  | mk r n =>
    cases r
    · intro h
      change s ≤ 3 at h
      change (if s < 3 then s + 1 else s) ≤ 3
      split
      · assumption
      · exact h
    · exact fun _ => Nat.zero_le _

#print axioms initial
#print axioms step

/-- info: ✅ No counterexample up to Depth 7 -/
#guard_msgs in
#bmc (max-depth: 7) [counterInit]

/-- info: ✅ Valid -/
#guard_msgs in
#kind (gen-cex: 0) (max-depth: 1) [counterInit]

end SourceMachine
