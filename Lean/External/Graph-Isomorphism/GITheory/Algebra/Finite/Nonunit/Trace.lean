module

public import GITheory.Algebra.Finite.Nonunit.Twist

@[expose] public section

/-!
# Finding a nontrivial twist by a trace identity

The sums in this file are mathematical witnesses only. The algorithm
will solve a list of linear systems, one for each possible exponent.
No list of the units of the extension field is used by the search.
-/

noncomputable section

namespace GI.FiniteAlgebra.Nonunit

open Module

variable {K L B : Type*} [Field K] [Field L] [Algebra K L] [Ring B] [Algebra K B]
  (φ : L →ₐ[K] B)

variable [Finite K] [Finite L]

def terms (i : ℕ) (y : B) (a : Lˣ) := φ ((a : L)⁻¹ ^ (Nat.card K ^ i)) * y * φ a

def component (i : ℕ) (y : B) :=
  let _ := Fintype.ofFinite Lˣ
  ∑ a : Lˣ, terms φ i y a

theorem component_twist (i : ℕ) (y : B) : Twist φ i (component φ i y) := by
  intro b
  by_cases hb : b = 0
  · rw [hb,zero_pow (Nat.pow_pos Nat.card_pos).ne',map_zero,zero_mul,mul_zero]
  let _ := Fintype.ofFinite Lˣ
  let u := Units.mk0 b hb
  unfold component
  rw [Finset.sum_mul,Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight u) _ _ ?_
  intro a
  change terms φ i y a * φ b = φ _ * terms φ i y (a*u)
  rw [terms,terms,Units.val_mul,show (u : L) = b from rfl]
  simp only [mul_assoc,← map_mul]
  rw [← mul_assoc (φ _),← mul_assoc (φ _),← map_mul,← mul_pow]
  simp [hb,mul_assoc]

omit [Finite K] in
theorem aggregate (y : B) :
    (∑ i ∈ Finset.range (finrank K L), component φ i y) =
      y * ∑ i ∈ Finset.range (finrank K L), component φ i 1 := by
  let _ := Fintype.ofFinite Lˣ
  unfold component
  dsimp only
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.range _),Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [terms,← Finset.sum_mul,← map_sum,← FiniteField.algebraMap_trace_eq_sum_pow,
    AlgHom.commutes,mul_one]
  rw [Algebra.commutes,mul_assoc]

omit [Finite K] in
theorem constant : component φ 0 1 = -1 := by
  let _ := Fintype.ofFinite Lˣ
  have h : ∀ a : Lˣ, terms φ 0 1 a = 1 := by
    intro a
    simp [terms,← map_mul]
  have hc : (Nat.card L : L) = 0 := by
    let _ := Fintype.ofFinite L
    simpa only [Nat.card_eq_fintype_card] using (Nat.cast_card_eq_zero L)
  have hb : (Fintype.card Lˣ : B) = -1 := by
    have hv : (Nat.card L : B) = 0 := by simpa using congrArg φ hc
    rw [← Nat.card_eq_fintype_card,Nat.card_units,Nat.cast_sub Nat.card_pos,hv]
    simp
  simp only [component,h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,hb]

end GI.FiniteAlgebra.Nonunit
