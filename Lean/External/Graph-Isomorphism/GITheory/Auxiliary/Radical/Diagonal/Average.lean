module

public import GITheory.Algebra.Finite.Inner

@[expose] public section

/-!
# A finite matrix diagonal by averaging over field units

We use a signed diagonal of weight minus one. The number of nonzero
scalars in a finite field is minus one in that field. Transferring
a scalar between the two arguments is a permutation of the average.
-/

noncomputable section

namespace GI.Auxiliary.Radical.Diagonal

open Matrix
open scoped Classical

variable {K Z ι : Type*} [Field K] [Fintype K] [AddCommGroup Z] [Fintype ι] [DecidableEq ι]

abbrev Block (ι K : Type*) := Matrix ι ι K

theorem weight (i r : ι) :
    ∑ u : Kˣ, single i r (u : K) * single r i (↑u⁻¹ : K) = -single i i (1 : K) := by
  classical
  simp only [single_mul_single_same,Units.mul_inv]
  change ∑ _ : Kˣ, (singleAddMonoidHom i i) (1 : K) = _
  rw [← map_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Fintype.card_units,
      Nat.cast_sub (Fintype.card_pos : 0 < Fintype.card K),Nat.cast_card_eq_zero,
      Nat.cast_one,zero_sub,map_neg]
  rfl

omit [Fintype ι] in
theorem shift (f : Block ι K →+ Block ι K →+ Z) (i j r : ι) (a : K) :
    ∑ u : Kˣ, f (single i r (a*u)) (single r j (↑u⁻¹ : K)) =
      ∑ u : Kˣ, f (single i r (u : K)) (single r j ((↑u⁻¹ : K)*a)) := by
  by_cases h : a = 0
  · simp [h]
  let c := Units.mk0 a h
  apply Fintype.sum_equiv (Equiv.mulLeft c)
  intro u
  change _ = f (single i r (↑(c*u) : K)) (single r j ((↑((c*u)⁻¹) : K)*c.val))
  rw [_root_.mul_inv_rev,Units.val_mul,Units.val_mul,mul_assoc,Units.inv_mul,mul_one]
  rfl

omit [Fintype K] in
theorem column (a : Block ι K) (j r : ι) (x : K) :
    a * single j r x = ∑ i, single i r (a i j*x) := by
  ext k l
  rw [Matrix.sum_apply]
  by_cases h : l = r
  · subst l
    simp [single_apply]
  · rw [mul_single_apply_of_ne _ _ _ _ _ h]
    simp [Ne.symm h]

omit [Fintype K] in
theorem row (a : Block ι K) (i r : ι) (x : K) :
    single r i x * a = ∑ j, single r j (x*a i j) := by
  ext k l
  rw [Matrix.sum_apply]
  by_cases h : k = r
  · subst k
    simp [single_apply]
  · rw [single_mul_apply_of_ne _ _ _ _ _ h]
    simp [Ne.symm h]

end GI.Auxiliary.Radical.Diagonal
