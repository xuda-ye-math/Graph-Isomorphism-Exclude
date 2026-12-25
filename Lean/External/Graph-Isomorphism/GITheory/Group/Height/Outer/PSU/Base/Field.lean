module

public import GITheory.Group.Unitary.Field

@[expose] public section

/-!
# The fixed field and affine trace fibers

A nonfixed scalar gives a basis of length two over the fixed field.
Every trace fiber is an affine translate of a skew line, including in
characteristic two. The multiplicative equation is solved directly.
-/

namespace GI.Height.OuterBudget.Unitary

open GI.Hermitian

variable {F : Type*} [Field F] [StarRing F] {z : F}

theorem fixed_card [Finite F] (hz : star z ≠ z) :
    Nat.card F = Nat.card (fixed F) ^ 2 := by
  refine le_antisymm (fixed_bound hz) ?_
  let u (p : fixed F × fixed F) : F := p.1 + (p.2 : F) * z
  have hi : Function.Injective u := by
    intro p q h
    change (p.1 : F) + (p.2 : F) * z = (q.1 : F) + (q.2 : F) * z at h
    have hs := congrArg star h
    rw [star_add,star_add,star_mul,star_mul,fixed_star,fixed_star,fixed_star,fixed_star] at hs
    have ht : ((p.2 : F) - q.2) * (star z - z) = 0 := by linear_combination hs - h
    have he := sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr hz))
    rw [he] at h
    exact Prod.ext (Subtype.ext (add_right_cancel h)) (Subtype.ext he)
  simpa only [Nat.card_prod,pow_two] using Nat.card_le_card_of_injective _ hi

theorem trace_surj (hz : star z ≠ z) (x : F) (hx : star x = x) :
    ∃ a : F, a + star a = x := by
  obtain ⟨b,hb⟩ := trace_one hz
  exact ⟨b*x,by rw [star_mul,hx,mul_comm x,← add_mul,hb,one_mul]⟩

theorem hilbert90 (hz : star z ≠ z) (x : F) (hx : star x * x = 1) :
    ∃ a : F, a ≠ 0 ∧ a / star a = x := by
  by_cases h : x + 1 = 0
  · obtain ⟨δ,hd,hs⟩ := skew hz
    refine ⟨δ,hd,?_⟩
    rw [hs,div_neg_eq_neg_div,div_self hd,eq_neg_of_add_eq_zero_left h]
  refine ⟨x+1,h,(div_eq_iff (star_ne_zero.mpr h)).mpr ?_⟩
  rw [star_add,star_one,mul_add,mul_one,mul_comm x (star x),hx,add_comm]

def traceEquiv {x a δ : F} (ha : a + star a = x) (hd : δ ≠ 0) (hs : star δ = -δ) :
    fixed F ≃ {b : F // b + star b = x} where
  toFun t := ⟨a + δ * t,by
    rw [star_add,star_mul,fixed_star,hs]
    linear_combination ha⟩
  invFun b := ⟨(b.val - a) / δ,by
    change star ((b.val - a) / δ) = (b.val - a) / δ
    have he : star b.val - star a = -(b.val - a) := by linear_combination b.property - ha
    rw [star_div₀,star_sub,he,hs,neg_div_neg_eq]⟩
  left_inv t := Subtype.ext (by
    change (a + δ * (t : F) - a) / δ = (t : F)
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hd])
  right_inv b := Subtype.ext (by
    change a + δ * ((b.val - a) / δ) = b.val
    rw [mul_div_cancel₀ _ hd,add_sub_cancel])

theorem trace_fiber_card (hz : star z ≠ z) (x : F) (hx : star x = x) :
    Nat.card {a : F // a + star a = x} = Nat.card (fixed F) := by
  obtain ⟨a,ha⟩ := trace_surj hz x hx
  obtain ⟨δ,hd,hs⟩ := skew hz
  exact Nat.card_congr (traceEquiv ha hd hs).symm

end GI.Height.OuterBudget.Unitary
