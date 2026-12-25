module

public import GITheory.Table.Subset.Choices
public import GITheory.Position.Budget.Index

@[expose] public section

/-!
# Lists of rows and the price of enumerating cosets

Use three sets per row. No row is repeated if each input position occurs once. The empty
domain yields no rows because the support must be nonempty.
-/

namespace GI.Position.BudgetTest

open Primitive Splitting
open Tables.Subset (choices mem_choices choices_nodup choices_length)

universe v
variable {X : Type v}

abbrev Row (X : Type v) := Finset X × Finset X × Finset X

def Admissible (n t : ℕ) (r : Row X) : Prop :=
  r.1.Nonempty ∧ r.1.card ≤ t ∧ r.2.1.card ≤ 1 ∧ r.2.2.card ≤ budget n

variable [DecidableEq X] (xs : List X) (t : ℕ)

def rows : List (Row X) :=
  ((choices xs t).filter fun I => decide I.Nonempty) ×ˢ
    (choices xs 1 ×ˢ choices xs (budget xs.length))

theorem mem_rows (hx : ∀ x, x ∈ xs) (r : Row X) :
    r ∈ rows xs t ↔ Admissible xs.length t r := by
  rcases r with ⟨I,U,J⟩
  simp only [rows,List.mem_product,List.mem_filter,mem_choices xs hx,Admissible]
  simp [and_assoc, and_comm]

theorem rows_nodup (h : xs.Nodup) : (rows xs t).Nodup :=
  ((choices_nodup h _).filter _).product ((choices_nodup h _).product (choices_nodup h _))

def rowLog (n t : ℕ) := height n * (t + (1 + budget n))

theorem rows_length : (rows xs t).length ≤ 2^rowLog xs.length t := by
  rw [rows,List.length_product,List.length_product]
  refine (Nat.mul_le_mul_right _ (List.length_filter_le _ _)).trans ?_
  refine (Nat.mul_le_mul (choices_length _ _) (Nat.mul_le_mul
    (choices_length _ _) (choices_length _ _))).trans ?_
  simp only [← pow_add]
  rw [rowLog,pow_mul]
  exact Nat.pow_le_pow_left (height_bound _) _

variable {S : Type*} [Group S] {A : Type v} [Group A]

noncomputable def kernel (f : S →* Wreath A X) (r : Row X) : Subgroup S :=
  test f r.1 r.2.1 r.2.2

omit [DecidableEq X] in
theorem price_index [Finite X] (f : S →* Wreath A X)
    (hl : ∀ i, Nat.card (WreathAction.localMap f i).range ≤ 2^t)
    {r : Row X} (hr : Admissible (Nat.card X) t r) :
    (kernel f r).index ≤ 2^(rowLog (Nat.card X) t + t * (t+1)) := by
  let n := Nat.card X
  have hn : Nat.card X ≤ 2^height n := (height_bound n).le
  have hw : 2^t * Nat.card X ≤ 2^(t + height n) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ hn
  refine (index_test f _ _ _ hl).trans ?_
  have h1 := (Nat.pow_le_pow_left hw (r.1.card+r.2.1.card)).trans
    (Nat.pow_le_pow_right (by positivity) (Nat.add_le_add hr.2.1 hr.2.2.1))
  have h2 := (Nat.pow_le_pow_left hn r.2.2.card).trans
    (Nat.pow_le_pow_right (by positivity) hr.2.2.2)
  refine (Nat.mul_le_mul h1 h2).trans ?_
  rw [← pow_mul, ← pow_mul, ← pow_add]
  apply le_of_eq
  unfold rowLog n
  congr 1
  ring

end GI.Position.BudgetTest
