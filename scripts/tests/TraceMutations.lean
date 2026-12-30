import Tests.StateMachine.Counter05
import Tests.StateMachine.Counter06
open Lean Elab Command

set_option Elab.async false

-- Inject one fault into the actual messages before the trace guard sees them.
elab "#damage " original:str replacement:str " in " cmd:command : command => do
  let before ← modifyGet fun st => (st.messages, {st with messages := {}})
  withReader ({ · with snap? := none }) do elabCommandTopLevel cmd
  let mut changed := false
  let mut edited := before
  let msgs := (← get).messages ++
    (← get).snapshotTasks.foldl (· ++ ·.get.getAll.foldl (· ++ ·.diagnostics.msgLog) MessageLog.empty) MessageLog.empty
  modify fun st => { st with snapshotTasks := #[] }
  for msg in msgs.toList do
    let s ← msg.data.toString
    let coord := " - «Test.Counter06.counterStateMachine.state@0»: "
    if !changed && ["prev_timer", "prev_state"].contains original.getString && s.startsWith coord then
      let value ← ofExcept (Test.CheckTrace.readValue (← getEnv) (s.drop coord.length))
      let [ctor, state, timer, prev, req, last] := value.splitOn " "
        | throwError "expected the five fields of the first induction state"
      unless ctor == "(Test.Counter06.CounterState.mk" && state == "Test.Counter06.State.Delay" &&
          prev != state && last == "3)" do throwError "unexpected depth-one witness"
      let newPrev := if original.getString == "prev_state" then replacement.getString else prev
      let newLast := if original.getString == "prev_timer" then replacement.getString ++ ")" else last
      let damaged := String.intercalate " " [ctor, state, timer, newPrev, req, newLast]
      let parsed ← ofExcept (Test.CheckTrace.readValue (← getEnv) damaged)
      if parsed == value then throwError "mutation did not change the seed"
      edited := edited.add {msg with data := toMessageData (coord ++ parsed)}
      changed := true
    else if !changed && (s.splitOn original.getString).length > 1 then
      edited := edited.add {msg with data := toMessageData (s.replace original.getString replacement.getString)}
      changed := true
    else
      edited := edited.add msg
  modify fun st => { st with messages := edited }
  unless changed do throwError "mutation did not reach any message"


-- Accept only the expected failure. Restore the command state so that terms
-- rejected by the kernel cannot enter the environment through error recovery.
elab "#expect_rejection " expected:str " in " cmd:command : command => do
  let before ← get
  let failures ← try
    modify fun st => { st with messages := {}, snapshotTasks := #[] }
    withReader ({ · with snap? := none }) do elabCommandTopLevel cmd
    let msgs := (← get).messages ++
      (← get).snapshotTasks.foldl (· ++ ·.get.getAll.foldl (· ++ ·.diagnostics.msgLog) MessageLog.empty) MessageLog.empty
    (msgs.toList.filter (·.severity == .error)).mapM fun msg => msg.data.toString
  finally
    set before
  if failures.isEmpty || !failures.all (·.startsWith expected.getString) then
    throwError m!"wrong outcome of negative trace test: {failures}"

#expect_rejection "Tactic `decide` proved that the proposition" in
#guard_trace invalidInput Test.Counter05.counter Test.Counter05.Request steps 0 base 3 in
#damage "Request.Idle" "Request.Reset" in
#bmc (max-depth: 6) [Test.Counter05.counter]

#expect_rejection "Tactic `decide` proved that the proposition" in
#guard_trace invalidState Test.Counter06.counterStateMachine Test.Counter06.Request steps 3 base 0 in
#damage "State.Delay" "State.Busy" in
#kind (max-depth: 3) [Test.Counter06.counterStateMachine]

#expect_rejection "expected ❌ Falsified, got ⚠️ Undetermined" in
#guard_trace unknown Test.Counter05.counter Test.Counter05.Request steps 0 base 3 in
#damage "❌ Falsified" "⚠️ Undetermined" in
#bmc (max-depth: 6) [Test.Counter05.counter]

#expect_rejection "trailing witness data" in
#guard_trace invalidFormat Test.Counter05.counter Test.Counter05.Request steps 0 base 3 in
#damage "Request.Idle" "Request.Idle extra" in
#bmc (max-depth: 6) [Test.Counter05.counter]

#expect_rejection "duplicate coordinate" in
#guard_trace duplicateInput Test.Counter05.counter Test.Counter05.Request steps 0 base 3 in
#damage "input@1" "input@2" in
#bmc (max-depth: 6) [Test.Counter05.counter]

-- At depth one the supplied state is a non-initial Delay state. Its last
-- field, prev_timer, is preserved by next. Zero makes the final invariant
-- true. Changing only prev_state to Delay breaks the previous invariant.
#expect_rejection "Tactic `decide` proved that the proposition" in
#guard_trace invalidFinal Test.Counter06.counterStateMachine Test.Counter06.Request steps 3 base 0 in
#damage "prev_timer" "0" in
#kind (max-depth: 3) [Test.Counter06.counterStateMachine]

#expect_rejection "Tactic `decide` proved that the proposition" in
#guard_trace invalidPrevious Test.Counter06.counterStateMachine Test.Counter06.Request steps 3 base 0 in
#damage "prev_state" "Test.Counter06.State.Delay" in
#kind (max-depth: 3) [Test.Counter06.counterStateMachine]
