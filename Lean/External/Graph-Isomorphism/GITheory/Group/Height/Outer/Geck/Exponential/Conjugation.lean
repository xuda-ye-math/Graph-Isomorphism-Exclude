module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.Nilpotent.Exp
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Nilpotent exponential conjugation on a bracket-stable subspace

Left multiplication by X and right multiplication by -X commute. The
exponential of their sum is conjugation by the exponential of X. This
reduces stability to the individual powers of the bracket operator,
without expanding the sixth power of a noncommutative polynomial.
-/

namespace GI.Geck.Bruhat

open IsNilpotent

variable {A : Type*} [Ring A] [Module ℚ A] {X : A}

private theorem exp_left (h : IsNilpotent X) (Y : A) :
    exp (LinearMap.mulLeft ℚ X) Y = exp X * Y := by
  obtain ⟨n,hn⟩ := h
  have hp : LinearMap.mulLeft ℚ X ^ n = 0 := by rw [LinearMap.pow_mulLeft,hn]; simp
  rw [exp_eq_sum hp,exp_eq_sum hn,LinearMap.sum_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [LinearMap.smul_apply,LinearMap.pow_mulLeft,smul_mul_assoc]
  rfl

private theorem exp_right (h : IsNilpotent X) (Y : A) :
    exp (LinearMap.mulRight ℚ X) Y = Y * exp X := by
  obtain ⟨n,hn⟩ := h
  have hp : LinearMap.mulRight ℚ X ^ n = 0 := by rw [LinearMap.pow_mulRight,hn]; simp
  rw [exp_eq_sum hp,exp_eq_sum hn,LinearMap.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [LinearMap.smul_apply,LinearMap.pow_mulRight,mul_smul_comm]
  rfl

theorem exp_conjugate (h : IsNilpotent X) (Y : A) :
    exp X * Y * exp (-X) =
      exp (LinearMap.mulLeft ℚ X + LinearMap.mulRight ℚ (-X)) Y := by
  have hl : IsNilpotent (LinearMap.mulLeft ℚ X) := by
    obtain ⟨n,hn⟩ := h
    exact ⟨n,by rw [LinearMap.pow_mulLeft,hn]; simp⟩
  have hr : IsNilpotent (LinearMap.mulRight ℚ (-X)) := by
    obtain ⟨n,hn⟩ := h.neg
    exact ⟨n,by rw [LinearMap.pow_mulRight,hn]; simp⟩
  rw [exp_add_of_commute (LinearMap.commute_mulLeft_right (R := ℚ) X (-X)) hl hr,
    mul_apply_eq_comp,exp_left h,exp_right h.neg,mul_assoc]

variable {K : Type*} [Field K] [CharZero K]

theorem exp_conjugate_mem [Module K A] (V : Submodule K A) (h : IsNilpotent X)
    (hb : ∀ Y ∈ V, X*Y - Y*X ∈ V) {Y : A} (hy : Y ∈ V) :
    exp X * Y * exp (-X) ∈ V := by
  let D := LinearMap.mulLeft ℚ X + LinearMap.mulRight ℚ (-X)
  have hp (n : ℕ) : (D ^ n) Y ∈ V := by
    induction n with
    | zero => rw [pow_zero]; exact hy
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp]
      change X * (D ^ n) Y + (D ^ n) Y * (-X) ∈ V
      rw [mul_neg,← sub_eq_add_neg]
      exact hb _ ih
  rw [exp_conjugate h,exp,LinearMap.sum_apply]
  refine V.sum_mem (fun i _ => ?_)
  rw [LinearMap.smul_apply,← Rat.cast_smul_eq_qsmul K]
  exact V.smul_mem _ (hp i)

theorem exp_cubic [Algebra K A] (a : K) (h : X^4 = 0) :
    exp (a • X) = 1 + a • X + (a^2/2) • (X^2) + (a^3/6) • (X^3) := by
  have hn : (a • X)^4 = 0 := by rw [smul_pow,h,smul_zero]
  rw [exp_eq_sum hn]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,← Rat.cast_smul_eq_qsmul K]
  norm_num [Nat.factorial,smul_pow,
    smul_smul,div_eq_mul_inv,mul_comm]

end GI.Geck.Bruhat
