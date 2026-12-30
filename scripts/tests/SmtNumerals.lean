import Blaster.Smt.EmitCommand

open Blaster.Smt

-- Both sides of the block boundaries, including long interior zero runs.
#eval show IO Unit from do
  for width in [0, 1, 17, 18, 19, 35, 36, 37, 71, 72, 73, 144, 288, 577, 1152] do
    let n := 10 ^ width
    for v in [n - 1, n, n + 1, 23 * n + 170, n * n + 90 * n + 1] do
      unless renderNumeral v == toString v do
        throw <| IO.userError s!"incorrect numeral at width {width}"
  for bits in [63, 64, 256, 511, 4096] do
    let p := 2 ^ bits
    for n in [p - 1, p, p + 1, p + p / 3] do
      unless renderNumeral n == toString n do
        throw <| IO.userError s!"incorrect numeral at {bits} bits"
  let s := renderNumeral (10 ^ 80000 + 7)
  unless s == ("1".pushn '0' 79999 ++ "7") do
    throw <| IO.userError "the final block was not padded correctly"
