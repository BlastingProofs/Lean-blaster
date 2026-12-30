/- Historical comparator only. Run with lean --run scripts/comparison/Z3Check.lean. -/
import Lean

open IO

def main : IO Unit := do
  let proc ← IO.Process.output { cmd := "z3", args := #["--version"] }
  if proc.exitCode == 0 then
    IO.println "Successfully ran z3:"
    IO.println proc.stdout
  else
    IO.eprintln "Failed to run z3:"
    IO.eprintln proc.stderr
