module

public import GIReduce.LogSquared.Coordinates.ChartWidth
public import GIReduce.Position.Batches.Mixed.Domain

@[expose] public section

/-!
# Faithful permutation degree of a mixed layout with listed local charts
-/

namespace GI.LogSquared.Coordinates


open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    (A : Layout G X ι) (w : ι → ℕ)

structure LinearLayout (u r p : ℕ) : Prop where
  slots : Fintype.card X ≤ u
  lower : 5 ≤ u
  width : 3 ≤ r
  cutoff : Nat.clog 2 (u+2) ≤ r
  charts : ∀ i, LinearChart.At (A.locals i) (w i) (Nat.clog 2 (u+2)) p
  bounded : ∀ x, w (A.color x) ≤ r
  letters : ∀ i, A.letter i → w i = 1

namespace LinearLayout

def mass := ∑ x, w (A.color x)

variable {A w} {u r p : ℕ} (h : LinearLayout A w u r p)

include h in
theorem order (x : X) : Nat.card (A.locals (A.color x)) ≤ 2^(r^2) :=
  (LinearChart.order (h.charts _)).trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (h.bounded x) _))

include h in
theorem degree [Finite G] : Nat.card A.Point ≤ u * 2^(r^2) :=
  (A.degree h.order).trans (Nat.mul_le_mul_right _ h.slots)

include h in
theorem total :
    ∃ D : ∀ i, LinearChart (A.locals i) (w i),
      (∀ i, Nat.clog 2 (u+2) ≤ w i → CharP (D i).F p) ∧
      (∑ x, (D (A.color x)).elements.rows.length) ≤ u * 2^(r^2) := by
  choose D hD using h.charts
  refine ⟨D,hD,?_⟩
  have ho (x : X) : (D (A.color x)).elements.rows.length ≤ 2^(r^2) :=
    (D (A.color x)).sizes.1.trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (h.bounded x) _))
  apply (Finset.sum_le_sum (s := Finset.univ) (fun x _ => ho x)).trans
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ h.slots

end LinearLayout
end GI.LogSquared.Coordinates

