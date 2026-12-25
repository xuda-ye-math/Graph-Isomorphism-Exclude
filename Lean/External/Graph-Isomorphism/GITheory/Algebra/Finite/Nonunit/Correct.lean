module

public import GITheory.Algebra.Finite.Nonunit.Average

@[expose] public section

/-!
# Correcting a twist by a prescribed norm

For a unit of twist i with i*m equal to the extension degree,
its m-th power belongs to the fixed field. Scaling by a norm
preimage of the inverse makes the m-th power equal to one.
-/

namespace GI.FiniteAlgebra.Nonunit

open Module

variable {K L B : Type*} [Field K] [Field L] [Algebra K L] [Ring B] [Algebra K B]
  (φ : L →ₐ[K] B)

variable {φ} {i m : ℕ} {y : B}

theorem scaled_power (h : Twist φ i y) (a : L) (m : ℕ) :
    (φ a*y)^m = φ (∏ j ∈ Finset.range m, a^(Nat.card K^(i*j))) * y^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,ih,pow_succ y,Finset.prod_range_succ,map_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (y^m),h.power m,mul_assoc]

variable [Finite K] [Finite L]

theorem relative (hi : 0 < i) (he : i*m = finrank K L) :
    finrank (fixedField K L i) L = m := by
  have hf := finrank_mul_finrank K (fixedField K L i) L
  rw [fixedField_finrank _ _ hi.ne' ⟨_,he.symm⟩,← he] at hf
  exact Nat.eq_of_mul_eq_mul_left hi hf

theorem scalarPower (hm : Maximal φ) (h : Twist φ i y) (he : i*m = finrank K L) :
    y^m ∈ φ.range :=
  hm _ (Twist.central (he ▸ h.power m))

omit [Finite L] in
theorem fixed [Nontrivial B] (h : Twist φ i y) (hu : IsUnit y) {z : L} (hz : φ z = y^m) :
    z ∈ fixedField K L i := by
  rw [mem_fixedField]
  apply φ.injective
  apply hu.mul_right_cancel
  change φ (z ^ Nat.card K ^ i) * y = φ z * y
  rw [← h,hz,← pow_succ,← pow_succ']

theorem corrected (h : Twist φ i y) (hi : 0 < i) (he : i*m = finrank K L)
    (z : (fixedField K L i)ˣ) (hz : φ z.val = y^m)
    {a : L} (ha : Algebra.norm (fixedField K L i) a = (↑z⁻¹ : fixedField K L i)) :
    (φ a*y)^m = 1 := by
  let D := fixedField K L i
  have hd : Nat.card D = Nat.card K ^ i := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := D),
      fixedField_finrank _ _ hi.ne' ⟨_,he.symm⟩]
  have ht := FiniteField.algebraMap_norm_eq_prod_pow D L a
  rw [ha,hd,relative hi he] at ht
  simp only [← pow_mul] at ht
  rw [scaled_power h,← ht,← hz]
  change φ ((algebraMap D L) (↑z⁻¹ : D)) * φ ((algebraMap D L) z.val) = 1
  rw [← map_mul,← map_mul,Units.inv_mul,map_one,map_one]

end GI.FiniteAlgebra.Nonunit
