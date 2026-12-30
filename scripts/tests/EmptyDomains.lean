import Blaster

namespace EmptyDomains
inductive E : Type
inductive One : Type where
  | point

-- Empty induction and a concrete constructor give independent certificates.
-- No type-class instance is required in either direction.
theorem impossible : ∀ _ : E, False := by blaster
theorem noElement : ¬ ∃ _ : E, True := by
  rintro ⟨e, _⟩
  exact impossible e
theorem mapExists : ∃ _ : E → Int, True := ⟨fun _ => 0, trivial⟩
theorem noInput : ∀ _ : E → Int, ¬ ∃ _ : E, True := fun _ => noElement
theorem lists : ∀ xs : List E, xs = [] := by
  intro xs
  cases xs with
  | nil => rfl
  | cons x _ => exact nomatch x
theorem oneExists : ∃ _ : One, True := by blaster
theorem nilExists : ∃ _ : List E, True := by blaster

-- Both interpretations of an abstract domain are possible.
theorem sizeVacant (f : E → Int) : ∀ d, f d > 0 := fun d => nomatch d
theorem zeroCountermodel : ¬ (∀ _ : One, (0 : Int) > 0) :=
  fun h => (by decide : ¬ ((0 : Int) > 0)) (h .point)

open Lean Meta in
run_meta do
  for n in [``impossible, ``noElement, ``mapExists, ``noInput, ``lists, ``oneExists, ``nilExists,
            ``sizeVacant, ``zeroCountermodel] do
    unless (← collectAxioms n).isEmpty do throwError "expected an axiom-free certificate for {n}"
  if (← synthInstance? (← mkAppM ``Inhabited #[mkConst ``One])).isSome then
    throwError "the singleton control must have no Inhabited instance"

/-- info: ✅ Expected Falsified -/
#guard_msgs in
#blaster (gen-cex: 0) (solve-result: 1) [∃ _ : E, True]

/-- info: ✅ Valid -/
#guard_msgs in
#blaster [∀ _ : E → Int, ∀ _ : E, False]

/-- info: ✅ Expected Falsified -/
#guard_msgs in
#blaster (gen-cex: 0) (solve-result: 1) [∀ _ : E → Int, False]

/-- info: ✅ Expected Falsified -/
#guard_msgs in
#blaster (gen-cex: 0) (solve-result: 1) [∀ _ : List E, False]

/-- info: ✅ Valid -/
#guard_msgs in
#blaster [∀ xs : List E, xs.length = 0]

/-- info: ✅ Expected Falsified -/
#guard_msgs in
#blaster (gen-cex: 0) (solve-result: 1) [∀ _ : One, False]

opaque Hidden : Type
axiom Arbitrary : Type

-- Membership of an abstract sort is not decided by the absence of an instance.
/-- info: ✅ Expected Undetermined -/
#guard_msgs in
#blaster (solve-result: 2) [∀ _ : Hidden, False]

/-- info: ✅ Expected Undetermined -/
#guard_msgs in
#blaster (solve-result: 2) [∃ _ : Hidden, True]

/-- info: ✅ Expected Undetermined -/
#guard_msgs in
#blaster (solve-result: 2) [∀ _ : Arbitrary, False]

/-- info: ✅ Expected Undetermined -/
#guard_msgs in
#blaster (solve-result: 2) [∃ _ : Arbitrary, True]

-- Wrapping the quantifier must not change its domain.
abbrev Alias := Hidden
abbrev EmptyAlias := E
abbrev SingletonAlias := One

-- Even a proof of Nonempty is not a proof of a bound on a size function.
-- Eliminate it only into Prop and keep the two hypotheses in disjoint scopes.
theorem positiveOnEmpty {D : Type} (h : ¬ Nonempty D) (size : D → Int) :
    ∀ d, size d > 0 := fun d => False.elim (h ⟨d⟩)

theorem refuteOnNonempty {D : Type} (h : Nonempty D) (size : D → Int)
    (bound : ∀ d, ¬ (size d > 0)) : ¬ (∀ d, size d > 0) := by
  obtain ⟨d⟩ := h
  exact fun hp => bound d (hp d)

theorem abstractEmpty (h : ¬ Nonempty Alias) (size : Alias → Int) :
    ∀ d, size d > 0 := positiveOnEmpty h size
theorem abstractInhabited (h : Nonempty Alias) : ¬ (∀ _ : Alias, (0 : Int) > 0) :=
  refuteOnNonempty h (fun _ => 0) (fun _ => (by decide : ¬ ((0 : Int) > 0)))
theorem abstractPositive (_ : Nonempty Alias) : ∀ _ : Alias, (1 : Int) > 0 :=
  fun _ => by decide

theorem aliasEmpty : ¬ Nonempty EmptyAlias := fun ⟨e⟩ => nomatch e
theorem aliasInhabited : Nonempty SingletonAlias := ⟨.point⟩

open Lean Meta in
run_meta do
  for n in [``positiveOnEmpty, ``refuteOnNonempty, ``aliasEmpty, ``aliasInhabited] do
    unless (← collectAxioms n).isEmpty do throwError "unexpected axiom in {n}"

/-- info: ✅ Valid -/
#guard_msgs in
#blaster [∀ _ : EmptyAlias, False]

/-- info: ✅ Expected Falsified -/
#guard_msgs in
#blaster (gen-cex: 0) (solve-result: 1) [∀ _ : SingletonAlias, False]


def noHidden := ∀ _ : Hidden, False
def indirect := noHidden

/-- info: ✅ Expected Undetermined -/
#guard_msgs in
#blaster (solve-result: 2) [¬ ∃ _ : Hidden, True]

/-- info: ✅ Expected Undetermined -/
#guard_msgs in
#blaster (solve-result: 2) [(∀ _ : Hidden, False) ∧ True]

/-- info: ✅ Expected Undetermined -/
#guard_msgs in
#blaster (solve-result: 2) [∀ _ : Alias, False]

/-- info: ✅ Expected Undetermined -/
#guard_msgs in
#blaster (solve-result: 2) [indirect]

/-- info: ✅ Expected Undetermined -/
#guard_msgs in
#blaster (solve-result: 2) [(∃ _ : Arbitrary, True) ∨ False]

/-- info: ✅ Expected Undetermined -/
#guard_msgs in
#blaster (only-optimize: 1) (solve-result: 2) [∀ _ : Hidden, False]

/-- info: ✅ Expected Undetermined -/
#guard_msgs in
#blaster (dump-smt-lib: 1) (solve-result: 2) [∀ _ : Hidden, False]

/-- info: ✅ Expected Undetermined -/
#guard_msgs in
#blaster (dump-smt-lib: 1) (only-smt-lib: 1) (solve-result: 2) [∀ _ : Hidden, False]

-- The contradiction below is confined to the theorem using the impossible
-- symbol. The neighbouring statement has a direct counterexample at n = 1.
inductive Box where
  | pack : E → Box
axiom impossibleMap : Nat → Box
theorem contradictory : ∀ n : Nat, n = 0 ∧ (∀ b : Box, impossibleMap n = b) := by
  nomatch impossibleMap 0

/-- error: ❌ Contradictory context: both the theorem and its negation have Lean proofs -/
#guard_msgs in
#blaster [contradictory]

def neighbour := ∀ n : Nat, n = 0 ∧ (∀ _ : E, False)
theorem refuteNeighbour : ¬ neighbour := fun h => (by decide : (1 : Nat) ≠ 0) (h 1).1

/-- info: ✅ Expected Falsified -/
#guard_msgs in
#blaster (gen-cex: 0) (solve-result: 1) [neighbour]

/-- info: ✅ Valid -/
#guard_msgs in
#blaster [∀ _ : E, False]

#print axioms refuteNeighbour
end EmptyDomains
