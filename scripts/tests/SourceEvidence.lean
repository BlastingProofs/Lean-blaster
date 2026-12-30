import Blaster

open Lean Meta

namespace SourceEvidence

-- Force the actual tactic to return a proof term, including under binders.
theorem impossibleBound : (∀ (f : Bool → Nat) (b : Bool), f b ≥ 7) → False := by
  blaster

theorem divAssoc (n d e : Nat) : n / (d * e) = n / d / e := by
  blaster

theorem divZero (n d : Nat) : n / 0 / d = n / (0 * d) := by
  blaster

inductive Payload where
  | leaf (n : Nat) (bounded : n < 8)
  | wrap (next : Payload)

def weight : Payload → Nat
  | .leaf n _ => n
  | .wrap t => 1 + weight t

theorem realize : ∃ t, weight t ≥ 9 := by
  blaster

def alternate := ∀ n : Nat, ∃ k : Nat, k + k + 1 = n
def onto := ∀ n : Nat, ∃ k : Nat, k + 0 = n
def openPremise := (∀ f : Nat → Nat, f 1 = f 1) → False
def impossibleWitness := ∃ t : Payload, weight t < 0
def badDivision := ∀ x y z : Nat, x / y / z = x / (y + z)
def emptySpecialization :=
  ∀ (β : Type), (∀ (x : β) (f : β → Nat), f x > 77) → ∀ (g : Bool → Nat), g false > 0

#print axioms impossibleBound
#print axioms divAssoc
#print axioms divZero
#print axioms realize

run_meta do
  for n in [``impossibleBound, ``divAssoc, ``divZero, ``realize] do
    let used ← collectAxioms n
    unless used.all (· == ``propext) do throwError "unexpected axioms in {n}: {used}"
  for n in [``alternate, ``emptySpecialization] do
    let p := mkConst n
    let some ev ← Blaster.Source.checkSource p | throwError "missing refutation of {n}"
    if ev.positive || ev.values.isEmpty then throwError "missing witness"
    let .ok ty := Kernel.check (← getEnv) (← getLCtx) ev.proof | throwError "ill-typed refutation"
    unless (Kernel.isDefEq (← getEnv) (← getLCtx) ty (mkNot p)).toOption == some true do
      throwError "wrong target"
  -- A failed search is inconclusive, including for a true surjectivity
  -- statement and an unrefutable universal hypothesis.
  for n in [``onto, ``badDivision, ``openPremise, ``impossibleWitness] do
    if (← Blaster.Source.checkSource (mkConst n)).isSome then
      throwError "unexpected decision for {n}"
  unless ← Blaster.Source.hasAbstractPremise (mkConst ``openPremise) do
    throwError "missed quantified premise"

#blaster (solve-result: 1) [alternate]
#blaster (solve-result: 1) [emptySpecialization]

-- A true implication outside the small candidate budget. A SAT model
-- omitting the constant function 5001 must not be reported as a CEX.
def largeBound := (∀ f : Nat → Nat, f 0 ≤ 5000) → False
theorem largeBoundValid : largeBound := by
  intro h
  exact (by decide : ¬ (5001 ≤ 5000)) (h (fun _ => 5001))

/-- info: ✅ Expected Undetermined -/
#guard_msgs in
#blaster (solve-result: 2) [largeBound]

end SourceEvidence
