-- Inspect the exported equation. Both Nat positions must be projected,
-- the signed Int parameter stays unchanged and neither export should include a seed.
import Blaster
namespace Projection
def mix (n : Nat) (k : Int) (m : Nat) : Int :=
  match n with
  | 0 => k
  | t+1 => k + mix t (k-1) (m+1)
#blaster (solver: keel) (random-seed: 42) (dump-smt-lib: 1) (only-smt-lib: 1) (solve-result: 2)
  [∀ (n m : Nat) (k : Int), mix n k m = k]
#blaster (random-seed: 123) (dump-smt-lib: 1) (only-smt-lib: 1) (solve-result: 2)
  [∀ (n m : Nat) (k : Int), mix n k m = k]
end Projection
