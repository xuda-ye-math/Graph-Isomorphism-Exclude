module

public import GITheory.Vector.Affine.Principal.Eigen
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Algebra.Basic

@[expose] public section

/-!
# Two averages on a signed operator family

The first average detects moving blocks and the second detects reversal.
All calculations are in the original field. The order used in the
averages need only be invertible as a scalar.
-/

namespace GI.Abelian.Letters

open Module

variable {R : Type*} [Ring R]

section Algebra

variable (F : Type*) [Field F] [Algebra F R] (a : Rˣ) (n : ℕ)

def average : Bool → End F R
  | false => LinearMap.mulLeft F (∑ j ∈ Finset.range n, ((a : R)^2)^j)
  | true => ∑ j ∈ Finset.range n, (LinearMap.mulLeft F ((a : R)^j)).comp
      (LinearMap.mulRight F ((↑a⁻¹ : R)^j))

theorem average_fixed (x : R) (h : (a : R)^2 * x = x) :
    average F a n false x = (n : F) • x := by
  have he (j : ℕ) : ((a : R)^2)^j * x = x := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,mul_assoc,h,ih]
  rw [average,LinearMap.mulLeft_apply,Finset.sum_mul]
  simp only [he,Finset.sum_const,Finset.card_range,Nat.cast_smul_eq_nsmul]

theorem average_moving (ha : a^n = 1) (x : R) (h : ∃ y, x = ((a : R)^2 - 1)*y) :
    average F a n false x = 0 := by
  obtain ⟨y,rfl⟩ := h
  have he : ((a : R)^2)^n = 1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,← Units.val_pow_eq_pow_val,ha,Units.val_one,one_pow]
  rw [average,LinearMap.mulLeft_apply,← mul_assoc,geom_sum_mul,he,sub_self,zero_mul]

theorem average_plain (x : R) (h : Commute (a : R) x) :
    average F a n true x = (n : F) • x := by
  have he (j : ℕ) : (a : R)^j * (x * (↑a⁻¹ : R)^j) = x := by
    rw [← mul_assoc,(h.pow_left j).eq,mul_assoc,← Units.val_pow_eq_pow_val,
      ← Units.inv_pow_eq_pow_inv,Units.mul_inv,mul_one]
  rw [average,LinearMap.sum_apply]
  simp only [LinearMap.comp_apply,LinearMap.mulLeft_apply,LinearMap.mulRight_apply,he,
    Finset.sum_const,Finset.card_range,Nat.cast_smul_eq_nsmul]

theorem average_reverse (x : R) (h : (a : R) * x = x * (↑a⁻¹ : R)) :
    average F a n true x = average F a n false x := by
  have hj (j : ℕ) : x * (↑a⁻¹ : R)^j = (a : R)^j * x := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,← mul_assoc,ih,mul_assoc,← h,← mul_assoc,pow_succ]
  rw [average,average,LinearMap.mulLeft_apply,LinearMap.sum_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [LinearMap.comp_apply,LinearMap.mulLeft_apply,LinearMap.mulRight_apply,hj,
    ← mul_assoc,← pow_add,← two_mul,pow_mul]

end Algebra
end GI.Abelian.Letters
