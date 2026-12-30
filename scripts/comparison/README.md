# Historical solver comparisons

These files preserve the former Z3 benchmark setup for reproducibility.
They are outside the Lake targets and GitHub workflow directory. The old
workflow paths and benchmark repositories refer to the historical setup.
Do not install these workflows as CI for the Keel runtime.

For an executable baseline, check out BlastingProofs/Lean-blaster at
`95a683e8ea4a254b7e326f786c27f0f9aa46a230` in a separate directory.
That revision supports both solvers. For a comparison of the same SMT input,
preserve the declarations, assertions, assumptions and query order. Record
the version, time limit and transport used for each run. Models may differ.
