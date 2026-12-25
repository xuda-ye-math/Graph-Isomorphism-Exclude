module

public import GIReduce.LogSquared.Coordinates.Scheme

@[expose] public section

/-!
# Label counts, total dimension and ordered comparisons
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section

variable {G : Type} [Group G] {ρ : LinearRight E G V} {D : Decomposition ρ}

namespace Refinement

variable [DecidableEq E] (R : Refinement D) (S : D.Scheme)
    (hd : 0 < finrank E V)

include hd

theorem count {m a c : ℕ} (hs : Fintype.card S.family.I ≤ m ^ a)
    (hr : (∏ x, Fintype.card (R.extra x).I) ≤ m ^ c) :
    Fintype.card (R.scheme S hd).family.I ≤ m ^ (a+c) := by
  rw [S.number] at hs
  rw [Decomposition.Scheme.number,pow_add]
  have he (x : D.X) : Fintype.card ((R.scheme S hd).pieces x).I =
      Fintype.card (S.pieces x).I * Fintype.card (R.extra x).I :=
    Fintype.card_prod _ _
  simp only [he,Finset.prod_mul_distrib]
  exact Nat.mul_le_mul hs hr

theorem bounds [Module.Finite E V] {m a c : ℕ} (hs : Fintype.card S.family.I ≤ m ^ a)
    (hr : (∏ x, Fintype.card (R.extra x).I) ≤ m ^ c) (hm : finrank E V ≤ m^4) :
    let A := (R.scheme S hd).family
    Fintype.card A.I ≤ m ^ (a+c) ∧
    (∑ i, finrank E (A.W i)) ≤ m ^ (a+c+4) ∧
    Fintype.card (A.I × A.I) ≤ m ^ ((a+c)*2) := by
  intro A
  have h := R.count S hd hs hr
  refine ⟨h,?_,?_⟩
  · calc
      _ ≤ ∑ _ : A.I, m^4 := Finset.sum_le_sum (fun i _ => (A.dimension i).trans hm)
      _ = Fintype.card A.I * m^4 := by rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
      _ ≤ _ := by rw [pow_add m (a+c)]; exact Nat.mul_le_mul_right _ h
  rw [Fintype.card_prod,pow_mul,pow_two]
  exact Nat.mul_le_mul h h

end Refinement
end

end GI.LogSquared.Coordinates

