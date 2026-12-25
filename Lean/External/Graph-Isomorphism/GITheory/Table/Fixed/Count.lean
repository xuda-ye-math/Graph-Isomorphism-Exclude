module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# Counting recursive table visits over one fixed series

The list contains abelian factor orders, starting at the bottom of the
current series. One stage creates at most t² f recursive visits on f rows
and continues scanning the higher stages in the same visit. The count
includes the original visit. The children can have different shapes.
-/

namespace GI.Tables.Fixed

def coefficient : List ℕ → ℕ
  | [] => 1
  | f :: l => coefficient l + f ^ 3 * coefficient l

theorem product (l : List ℕ) : coefficient l = (l.map fun f => 1 + f ^ 3).prod := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    rw [coefficient, ih, List.map_cons, List.prod_cons, Nat.add_mul, Nat.one_mul]

theorem factor_price {f : ℕ} (hf : 2 ≤ f) : 1 + f ^ 3 ≤ f ^ 4 := by
  calc
    _ ≤ f ^ 3 + f ^ 3 := Nat.add_le_add_right (Nat.one_le_pow _ _ (by omega)) _
    _ = f ^ 3 * 2 := (Nat.mul_two _).symm
    _ ≤ f ^ 3 * f := Nat.mul_le_mul_left _ hf
    _ = _ := (Nat.pow_succ _ _).symm

theorem coefficient_le {l : List ℕ} (h : ∀ f ∈ l, 2 ≤ f) : coefficient l ≤ l.prod ^ 4 := by
  induction l with
  | nil => exact le_rfl
  | cons f l ih =>
    rw [List.forall_mem_cons] at h
    rw [product, List.map_cons, List.prod_cons, ← product l, List.prod_cons, Nat.mul_pow]
    exact Nat.mul_le_mul (factor_price h.1) (ih h.2)

theorem visit_budget {l : List ℕ} {b : ℕ} (h : ∀ f ∈ l, 2 ≤ f)
    (hm : l.prod ≤ b ^ 4) : coefficient l ≤ b ^ 16 := by
  apply le_trans (coefficient_le h)
  have he := Nat.pow_le_pow_left hm 4
  rw [← Nat.pow_mul] at he
  exact he

/-- At each stage there are at most t² ordered parent pairs and at
most f choices of a target child for each such pair. -/
inductive Cascade : List ℕ → ℕ → Type
  | finish (t : ℕ) : Cascade [] t
  | stage {l : List ℕ} {t f m : ℕ} (above : Cascade l t) (children : Fin m → Cascade l f)
      (bound : m ≤ t ^ 2 * f) : Cascade (f :: l) t

namespace Cascade

def visits : {l : List ℕ} → {t : ℕ} → Cascade l t → ℕ
  | _, _, .finish _ => 1
  | _, _, .stage above children _ => above.visits + ∑ i, (children i).visits

variable {l : List ℕ} {t b : ℕ} (p : Cascade l t)

theorem visits_le (ht : 1 ≤ t) (h : ∀ f ∈ l, 2 ≤ f) : p.visits ≤ t ^ 2 * coefficient l := by
  induction p with
  | finish t =>
    rw [visits, coefficient, Nat.mul_one]
    exact Nat.one_le_pow _ _ ht
  | @stage l t f m above children hm ih ihc =>
    rw [List.forall_mem_cons] at h
    rw [visits, coefficient, Nat.mul_add]
    apply Nat.add_le_add (ih ht h.2)
    calc
      _ ≤ ∑ _ : Fin m, f ^ 2 * coefficient l :=
        Finset.sum_le_sum (fun i _ => ihc i (le_trans (by decide) h.1) h.2)
      _ = m * (f ^ 2 * coefficient l) := by simp
      _ ≤ t ^ 2 * f * (f ^ 2 * coefficient l) := Nat.mul_le_mul_right _ hm
      _ = _ := by rw [Nat.mul_assoc, ← Nat.mul_assoc f, ← Nat.pow_succ']

theorem visits_bound (ht : 1 ≤ t) (h : ∀ f ∈ l, 2 ≤ f) (hm : l.prod ≤ b ^ 4) :
    p.visits ≤ t ^ 2 * b ^ 16 :=
  le_trans (p.visits_le ht h) (Nat.mul_le_mul_left _ (visit_budget h hm))

end Cascade

end GI.Tables.Fixed
