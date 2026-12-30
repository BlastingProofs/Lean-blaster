import Tests.StateMachine.CheckTrace

open Blaster.StateMachine

namespace Test.Counter05


inductive Request where
  | Idle : Request
  | Reset : Request

instance counter : StateMachine Request Nat where
  init _ := 0
  next i s :=
    match i with
    | .Reset => 0
    | _ => if s < 3 then s + 1
           else s

  assumptions _ _ := True -- no assumptions

  invariants _ s :=
    s ≤ 2

#guard_trace bmcTrace Test.Counter05.counter Test.Counter05.Request steps 0 base 3 in
#bmc (max-depth: 6) [counter]

#guard_trace kindTrace Test.Counter05.counter Test.Counter05.Request steps 2 base 3 in
#kind (max-depth: 3) [counter]

end Test.Counter05
