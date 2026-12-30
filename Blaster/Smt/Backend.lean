import Lean
import Blaster.Command.Options

namespace Blaster.Smt

open Blaster.Options

private def minZ3Version : String := "5.4.0"

/-- Transport for an interactive solver session. Commands and responses use SMT-LIB. -/
structure SolverSession where
  send : String → IO Unit
  readLine : IO String
  wait : IO UInt32
  abort : IO Unit

/-- A successful `tryWait` reaps the POSIX child. Cache its status for later cleanup. -/
private def pollExit {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg)
    (exitStatus : IO.Ref (Option UInt32)) : IO (Option UInt32) := do
  if let some result ← exitStatus.get then return some result
  let result ← child.tryWait
  if result.isSome then exitStatus.set result
  return result

private def waitUntilExit {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg)
    (exitStatus : IO.Ref (Option UInt32)) (deadline : Nat) : IO (Option UInt32) := do
  repeat
    if let some result ← pollExit child exitStatus then return some result
    if (← IO.monoMsNow) ≥ deadline then return none
    IO.sleep 10
  return none

private def killProcessGroup (pid : UInt32) : IO Unit := do
  unless System.Platform.isWindows do
    let killer ← IO.Process.spawn {
      cmd := "/bin/kill", args := #["-KILL", "--", s!"-{pid}"]
      stdin := .null, stdout := .null, stderr := .null
    }
    discard <| killer.wait

private def stopChild {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg)
    (exitStatus : IO.Ref (Option UInt32)) : IO Unit := do
  if (← exitStatus.get).isSome then return
  if System.Platform.isWindows then
    try child.kill catch e =>
      if (← pollExit child exitStatus).isNone then throw e
  else
    -- Signal the process group before reaping the leader, even if it has exited.
    killProcessGroup child.pid
  if (← waitUntilExit child exitStatus ((← IO.monoMsNow) + 1000)).isNone then
    throw <| IO.userError "the SMT solver process did not terminate"

/-- Probe without waiting indefinitely for a solver that fails to start or respond. -/
private def probeVersion (cmd : String) (args : Array String) : IO (UInt32 × String) := do
  let child ← IO.Process.spawn {
    cmd, args, stdin := .null, stdout := .piped, stderr := .null, setsid := true
  }
  let exitStatus ← IO.mkRef none
  let stdout ← IO.asTask child.stdout.readToEnd .dedicated
  let deadline := (← IO.monoMsNow) + 3000
  repeat
    if let some exitCode ← pollExit child exitStatus then
      if ← IO.hasFinished stdout then
        return (exitCode, ← IO.ofExcept stdout.get)
    if (← IO.monoMsNow) ≥ deadline then
      if (← pollExit child exitStatus).isSome then
        -- A background child can inherit stdout and keep this probe's pipe open.
        killProcessGroup child.pid
      else
        stopChild child exitStatus
      throw <| IO.userError "the version probe timed out"
    IO.sleep 10
  throw <| IO.userError "the version probe stopped"

private def findZ3 : IO (String × Array String) := do
  let candidates : Array (String × Array String) := #[("z3", #[]), ("wsl", #["z3"])]
  let mut failures := #[]
  for (cmd, initialArgs) in candidates do
    let label := String.intercalate " " (cmd :: initialArgs.toList)
    try
      let (status, _) ← probeVersion cmd (initialArgs.push "-version")
      if status == 0 then return (cmd, initialArgs ++ #["-in", "-smt2"])
      failures := failures.push s!"Candidate '{label}': exit code {status}"
    catch e =>
      failures := failures.push s!"Candidate '{label}': {e}"
  let attempts := String.intercalate "\n" failures.toList
  throw <| IO.userError s!"❌ Could not find a working Z3 ≥ {minZ3Version}.\n\nTried:\n{attempts}"

private def supportedKeelVersion (output : String) : Bool :=
  match output.trim.splitOn " " with
  | ["Keel", version] =>
    match version.splitOn "." with
    | "2" :: minor :: patch =>
      (minor.toNat?.any (· ≥ 1)) && patch.all (fun value => value.toNat?.isSome)
    | _ => false
  | _ => false

private def findKeel : IO (String × Array String) := do
  let cmd := (← IO.getEnv "KEEL_CMD").getD "keel"
  let (status, version) ←
    try probeVersion cmd #["--version"]
    catch e =>
      throw <| IO.userError s!"Could not start Keel at '{cmd}'. Set KEEL_CMD to the path of a Keel 2.01 or later 2.x executable. {e}"
  unless status == 0 && supportedKeelVersion version do
    throw <| IO.userError s!"Unsupported Keel executable at '{cmd}' (exit code {status}, version '{version.trim}'). Set KEEL_CMD to a Keel 2.01 or later 2.x executable."
  return (cmd, #["--v2-cycle", "--interactive"])

private def checkExitOutput {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg)
    (readOutput : IO String) (solver : Solver) : IO Unit := do
  let output ← IO.asTask readOutput .dedicated
  let deadline := (← IO.monoMsNow) + 1000
  repeat
    if ← IO.hasFinished output then
      let trailing := (← IO.ofExcept output.get).trim
      -- Z3 may acknowledge (exit) when :print-success is set. Keel closes stdout.
      unless trailing.isEmpty || (solver == .z3 && trailing == "success") do
        throw <| IO.userError s!"unexpected output after (exit): {trailing}"
      return
    if (← IO.monoMsNow) ≥ deadline then
      killProcessGroup child.pid
      throw <| IO.userError "the SMT solver did not close stdout after (exit)"
    IO.sleep 10

/-- Start the subprocess adapter for the selected solver. Stderr never enters the response stream. -/
def spawnSolverSession (solver : Solver) : IO SolverSession := do
  let (cmd, args) ← match solver with
    | .z3 => findZ3
    | .keel => findKeel
  let child ← IO.Process.spawn {
    cmd, args, stdin := .piped, stdout := .piped, stderr := .inherit, setsid := true
  }
  let exitStatus ← IO.mkRef none
  return {
    send := fun command => do
      child.stdin.putStr command
      child.stdin.flush
    readLine := child.stdout.getLine
    wait := do
      let some result ← waitUntilExit child exitStatus ((← IO.monoMsNow) + 1000)
        | do
          stopChild child exitStatus
          throw <| IO.userError "the SMT solver did not exit after (exit)"
      if result == 0 then checkExitOutput child child.stdout.readToEnd solver
      else killProcessGroup child.pid
      return result
    abort := stopChild child exitStatus
  }

private inductive Quote where
  | none
  | string
  | symbol
deriving BEq, Inhabited

/-- Read one SMT-LIB response, preserving multiline values and SMT-LIB string escapes. -/
def readSmtResponse (readLine : IO String) : IO String := do
  let mut lines : Array String := #[]
  let mut quote : Quote := .none
  let mut depth := 0
  let mut started := false
  let mut finished := false
  repeat
    let raw ← readLine
    if raw.isEmpty then
      throw <| IO.userError "unexpected EOF from the SMT solver"
    unless raw.endsWith "\n" do
      throw <| IO.userError "incomplete response from the SMT solver"
    let line := raw.replace "\r\n" "\n"
    let chars := line.toList.toArray
    let mut skipDoubleQuote := false
    for i in [:chars.size] do
      let c := chars[i]!
      if skipDoubleQuote then
        skipDoubleQuote := false
        continue
      match quote with
      | .string =>
        if c == '"' then
          if chars[i+1]? == some '"' then skipDoubleQuote := true
          else
            quote := .none
            finished := depth == 0
      | .symbol =>
        if c == '|' then
          quote := .none
          finished := depth == 0
      | .none =>
        if c == ';' then
          if started && depth == 0 then finished := true
          break
        if c.isWhitespace then
          if started && depth == 0 then finished := true
          continue
        if finished || (started && depth == 0 && (c == '(' || c == ')' || c == '"' || c == '|')) then
          throw <| IO.userError "multiple or malformed responses from the SMT solver"
        started := true
        match c with
        | '(' => depth := depth + 1
        | ')' =>
          if depth == 0 then
            throw <| IO.userError "unexpected closing parenthesis from the SMT solver"
          depth := depth - 1
          finished := depth == 0
        | '"' => quote := .string
        | '|' => quote := .symbol
        | _ => pure ()
    if started then lines := lines.push line
    if finished then return String.join lines.toList
  throw <| IO.userError "the SMT solver sent no response"

end Blaster.Smt
