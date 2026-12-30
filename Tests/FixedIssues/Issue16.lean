import Lean
import Blaster

-- An abstract function sort can omit constant functions. In Lean the
-- constant-zero function refutes each premise, so all three implications
-- are valid. Independent proofs below keep these expectations explicit.

namespace Tests.Issue16

mutual
  inductive Attribute (α : Type u) where
  | Named (n : String)
  | Pattern (p : List (Term α))
  | Qid (n : String) (p : Except (Option (Term α)) (List (Attribute α)))

  inductive Term (α : Type u) where
  | Ident (s : String)
  | Seq (x : List α)
  | App (nm : String) (args : List (Term α))
  | Annotated (t : Term α) (annot : List (Attribute α))

end

/-- info: ✅ Valid -/
#guard_msgs in
#blaster
       [ (∀ (x : Int) (f : Int → Nat), f x > 2) →
         (∀  (x y : Int) (f : Int → Nat), f x + f y > 20)
       ]

/-- info: ✅ Valid -/
#guard_msgs in
#blaster
       [ (∀ (β : Type) (x : Term (List β)) (f : Term (List β) → Nat), f x > 0) →
         (∀ (α : Type) (x y : Term (List α)) (f : Term (List α) → Nat), f x + f y > 20)
       ]

/-- info: ✅ Valid -/
#guard_msgs in
#blaster
       [ (∀ (β : Type) (x : Term (List β)) (g : Term (List β) → Nat), g x > 10) →
         (∀ (α : Type) (x y : Term (List α)) (f : Term (List α) → Nat), f x + f y > 30)
       ]


theorem constant_zero_1 :
    (∀ (x : Int) (f : Int → Nat), f x > 2) →
         (∀  (x y : Int) (f : Int → Nat), f x + f y > 20) := by
  intro h
  exact False.elim ((by decide : ¬ (0 > 2)) (h 0 (fun _ => 0)))

theorem constant_zero_2 :
    (∀ (β : Type) (x : Term (List β)) (f : Term (List β) → Nat), f x > 0) →
         (∀ (α : Type) (x y : Term (List α)) (f : Term (List α) → Nat), f x + f y > 20) := by
  intro h
  exact False.elim ((by decide : ¬ (0 > 0)) (h Nat (.Ident "") (fun _ => 0)))

theorem constant_zero_3 :
    (∀ (β : Type) (x : Term (List β)) (g : Term (List β) → Nat), g x > 10) →
         (∀ (α : Type) (x y : Term (List α)) (f : Term (List α) → Nat), f x + f y > 30) := by
  intro h
  exact False.elim ((by decide : ¬ (0 > 10)) (h Nat (.Ident "") (fun _ => 0)))

end Tests.Issue16
