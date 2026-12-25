module

public import GITheory.Group.Classical.Forms
public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section

/-!
# Two scalars for a hyperbolic basis

Over a finite field with a nonidentity involution, there is a scalar
of norm minus one and a scalar of trace one. In odd characteristic
the norm equation is a binary quadratic equation over the fixed field.
-/

namespace GI.Hermitian

open Polynomial
variable {F : Type*} [Field F] [StarRing F]

def fixed (F : Type*) [Field F] [StarRing F] : Subfield F :=
  (starRingEnd F).eqLocusField (RingHom.id F)

theorem fixed_star (x : fixed F) : star (x : F) = x := x.property

theorem skew {z : F} (hz : star z ≠ z) : ∃ δ : F, δ ≠ 0 ∧ star δ = -δ :=
  ⟨star z - z,sub_ne_zero.mpr hz,by rw [star_sub,star_star,neg_sub]⟩

theorem trace_one {z : F} (hz : star z ≠ z) : ∃ β : F, β + star β = 1 := by
  refine ⟨z / (z - star z),?_⟩
  have he : star z - z = -(z - star z) := (neg_sub _ _).symm
  rw [star_div₀,star_sub,star_star,he,div_neg_eq_neg_div,← sub_eq_add_neg,
    ← sub_div,div_self (sub_ne_zero.mpr (Ne.symm hz))]

theorem fixed_bound [Finite F] {z : F} (hz : star z ≠ z) :
    Nat.card F ≤ Nat.card (fixed F) ^ 2 := by
  let f (p : fixed F × fixed F) := (p.1 : F) + p.2 * z
  have hf : Function.Surjective f := by
    intro x
    let b := (x - star x) / (z - star z)
    have hb : star b = b := by
      unfold b
      rw [star_div₀,star_sub,star_sub,star_star,star_star,← neg_sub x,← neg_sub z,neg_div_neg_eq]
    have ha : star (x-b*z) = x-b*z := by
      rw [star_sub,star_mul,hb]
      have hw : b * (z-star z) = x-star x :=
        div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hz))
      rw [mul_sub] at hw
      linear_combination hw
    exact ⟨(⟨x-b*z,ha⟩,⟨b,hb⟩),sub_add_cancel _ _⟩
  simpa only [Nat.card_prod,pow_two] using Nat.card_le_card_of_surjective f hf

private theorem quadratic {K : Type*} [Field K] [Finite K] (ho : (2 : K) ≠ 0)
    {δ : K} (hd : δ ≠ 0) : ∃ a b : K, a^2 - δ * b^2 = -1 := by
  let _ := Fintype.ofFinite K
  have hp : ringChar K ≠ 2 := by
    intro he
    have h := CharP.cast_eq_zero K (ringChar K)
    exact ho (by simpa [he] using h)
  have hf : (X ^ 2 + C (1 : K)).degree = 2 := degree_X_pow_add_C (by decide : 0 < 2) _
  have hg : (C (-δ) * X ^ 2).degree = 2 := by
    rw [degree_C_mul (neg_ne_zero.mpr hd),degree_X_pow]
    rfl
  obtain ⟨a,b,hab⟩ := FiniteField.exists_root_sum_quadratic hf hg
    (FiniteField.odd_card_of_char_ne_two hp)
  simp only [eval_add,eval_pow,eval_X,eval_C,eval_mul] at hab
  exact ⟨a,b,by linear_combination hab⟩

theorem norm_neg_one [Finite F] {z : F} (hz : star z ≠ z) :
    ∃ α : F, star α * α = -1 := by
  by_cases he : (2 : F) = 0
  · exact ⟨1,by rw [star_one,one_mul]; exact eq_neg_of_add_eq_zero_left (by rwa [one_add_one_eq_two])⟩
  obtain ⟨δ,hd,hs⟩ := skew hz
  let q : fixed F := ⟨δ^2,show star (δ^2) = δ^2 by rw [star_pow,hs,neg_sq]⟩
  have hq : q ≠ 0 := fun h => pow_ne_zero 2 hd (congrArg Subtype.val h)
  have ho : (2 : fixed F) ≠ 0 := fun h => he (by
    rw [← one_add_one_eq_two] at h ⊢; exact congrArg Subtype.val h)
  obtain ⟨a,b,hab⟩ := quadratic ho hq
  have he' : (a : F)^2 - δ^2 * (b : F)^2 = -1 := by
    simpa [q] using congrArg (fun x : fixed F => (x : F)) hab
  refine ⟨(a : F) + δ * b,?_⟩
  rw [star_add,star_mul,fixed_star,fixed_star,hs,← he']
  ring

end GI.Hermitian
