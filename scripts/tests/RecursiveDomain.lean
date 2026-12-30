import Init

/- A model of the emitted formula for Tests.Smt.SmtList.SmtListTake, line 47.
   The transcription is manual. The SMT sort Nat is Int, so even the list
   sort contains values which do not come from Lean lists of naturals. -/
namespace CorrectedTake

def project (n : Int) : Int := if 0 ≤ n then n else 0

theorem project_nat (n : Nat) : project n = n :=
  if_pos (Int.natCast_nonneg _)

theorem project_eq (x : Int) : project x = (x.toNat : Int) := by
  cases x with
  | ofNat n => exact project_nat n
  | negSucc i =>
    exact if_neg (Int.not_le.mpr (Int.negSucc_lt_zero i))

-- The extension is pointwise identical on all source arguments.
theorem restrict {β γ : Type} (body : Int → β → γ) (n : Nat) (xs : β) :
    body (project n) xs = body n xs := by rw [project_nat]

-- SMT selectors are total. Their defaults on nil are not specified.
def rawTake {α : Type} (n : Int) (xs : List α) := xs.take n.toNat

def bridge {α : Type} [DecidableEq α] (hd : List α → α) (tl : List α → List α)
    (n : Int) (xs : List α) :=
  if 0 = n then [] else if 1 ≤ n ∧ xs = [] then []
  else hd xs :: rawTake (n - 1) (tl xs)

theorem bridge_total {α : Type} [DecidableEq α] (hd : List α → α) (tl : List α → List α)
    (head_cons : ∀ a xs, hd (a :: xs) = a) (tail_cons : ∀ a xs, tl (a :: xs) = xs)
    (n : Int) (xs : List α) :
    rawTake n xs = bridge hd tl (project n) xs := by
  rw [project_eq]
  unfold rawTake
  cases n.toNat with
  | zero => simp [bridge]
  | succ k =>
    have ne : (0 : Int) ≠ ((k+1 : Nat) : Int) := Ne.symm (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero k))
    have pos : (1 : Int) ≤ ((k+1 : Nat) : Int) := Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le k))
    have pred : ((k+1 : Nat) : Int) - 1 = k := by simp
    cases xs with
    | nil => simp only [bridge, if_neg ne, pos, and_self, if_true, List.take_nil]
    | cons a xs =>
      simp only [bridge, if_neg ne, List.cons_ne_nil, and_false, if_false, head_cons,
        tail_cons, rawTake, pred, Int.toNat_natCast, List.take_succ_cons]

theorem on_source (xs : List Nat) (n : Nat) :
    rawTake n (xs.map Int.ofNat) = (xs.take n).map Int.ofNat := by
  simp [rawTake, List.map_take]

abbrev L := List Int
def isNat (n : Int) := 0 ≤ n
def isList (xs : L) := ∀ n ∈ xs, isNat n
def isListBody : L → Prop
  | [] => True
  | x :: xs => isNat x ∧ isListBody xs

-- One inhabitant of the uninterpreted arrow sort suffices in this query.
abbrev Arrow := Unit
def app (_ : Arrow) (_ : L) : Int := 1
def isFun (_ : Arrow) : Prop := True
def hd (xs : L) := xs.headD 0
def tl (xs : L) := xs.tail

-- The projected equation uniquely fixes the behavior on the whole
-- domain. This also rules out interpreting a nonempty prefix as nil.
def equation (t : Int → L → L) :=
  ∀ i xs, t i xs =
    if 0 = project i then [] else
    if 1 ≤ project i ∧ xs = [] then [] else hd xs :: t (project i - 1) (tl xs)

theorem unique (t : Int → L → L) (h : equation t) (i : Int) (xs : L) :
    t i xs = rawTake i xs := by
  have positive (k : Nat) (ys : L) : t k ys = ys.take k := by
    induction k generalizing ys with
    | zero => rw [h]; simp [project]
    | succ k ih =>
      rw [h, project_nat]
      have ne : (0 : Int) ≠ ((k+1 : Nat) : Int) := Ne.symm (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero k))
      have pos : (1 : Int) ≤ ((k+1 : Nat) : Int) := Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le k))
      have pred : ((k+1 : Nat) : Int) - 1 = k := by simp
      cases ys with
      | nil => simp only [if_neg ne, pos, and_self, if_true, List.take_nil]
      | cons a ys =>
        simp only [if_neg ne, List.cons_ne_nil, and_false, if_false, pred, ih, List.take_succ_cons]
        rfl
  cases i with
  | ofNat n => exact positive n xs
  | negSucc n => rw [h, project_eq]; simp [rawTake]

theorem negative_count (t : Int → L → L) (h : equation t) (k : Nat) (xs : L) :
    t (.negSucc k) xs = [] := by rw [unique t h]; rfl

theorem positive_count (t : Int → L → L) (h : equation t) (x : Int) (xs : L) :
    t 1 (x :: xs) = [x] := by rw [unique t h]; rfl

theorem rejects_empty : ¬ equation (fun _ _ => []) := by
  intro h
  have absurd : ([] : L) = [0] := positive_count _ h 0 []
  cases absurd

#print axioms unique
#print axioms rejects_empty

-- All quantified assertions from the export, including the bridge at
-- all integers and the full negated goal. No appeal to a solver.
def constraints (xs : L) (f : Arrow) : Prop :=
  (∀ a, isListBody a ↔ isList a) ∧
  (∀ g, (∀ a, isNat (app g a)) ↔ isFun g) ∧
  (∀ g h, isFun g → isFun h → g = h → ∀ a, isList a → app g a = app h a) ∧
  (∀ g h, isFun g → isFun h → (∀ a, isList a → app g a = app h a) → g = h) ∧
  (∀ g a b, isFun g → isList a → isList b → a = b → app g a = app g b) ∧
  (∀ i a, rawTake i a = bridge hd tl (project i) a) ∧
  ¬ (isList xs → isFun f → 0 = app f (0 :: rawTake 1 xs))

theorem model : constraints [] () := by
  refine ⟨?_, ?_, ?_, ?_, ?_, bridge_total hd tl (fun _ _ => rfl) (fun _ _ => rfl), ?_⟩
  · intro a
    induction a with
    | nil => simp [isListBody, isList]
    | cons x xs ih => simp [isListBody, ih, isList]
  · intro g
    exact ⟨fun _ => trivial, fun _ _ => (by decide : (0 : Int) ≤ 1)⟩
  · exact fun _ _ _ _ _ _ _ => rfl
  · exact fun g h _ _ _ => Subsingleton.elim g h
  · exact fun _ _ _ _ _ _ _ => rfl
  · intro h
    exact (by decide : (0 : Int) ≠ 1) (h (by simp [isList]) trivial)

theorem source : ¬ (∀ (xs : List Nat) (f : List Nat → Nat), f (List.take 2 (0 :: xs)) = 0) :=
  fun h => Nat.succ_ne_zero 0 (h [] (fun _ => 1))

#print axioms model
#print axioms on_source
#print axioms source
end CorrectedTake
