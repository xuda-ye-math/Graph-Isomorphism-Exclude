module

public import GITheory.Group.Height.Outer.PSU.Field.Chart
public import GITheory.Group.Height.Outer.PSU.Base.Norm

@[expose] public section

/-!
# A single orientation on all unitary pencils

Two lines of different types must be orthogonal, by the skew part of the
translation law. After scaling one of them, their sum is isotropic.
The vanishing shift on that sum rules out different types, even when
the characteristic is two or the middle space is one dimensional.
-/

namespace GI.Height.OuterBudget.Unitary

variable {F ι : Type*} [Field F] [StarRing F] [Fintype ι]
variable {δ u : F} {A : (ι → F) →+ (ι → F)} {D : (ι → F) → F}

theorem ChartLaw.skew (h : ChartLaw δ A D) (x y : ι → F) :
    star (B x y - B (A x) (A y)) = B x y - B (A x) (A y) := by
  have he := h.defect y x
  rw [add_comm y x,h.defect] at he
  rw [star_sub,star_B,star_B]
  linear_combination -he

theorem ChartLaw.linear_pair (h : ChartLaw δ A D) (hu : star u ≠ u)
    {x : ι → F} (hx : ∀ c : F, A (c • x) = c • A x) (y : ι → F) :
    B (A x) (A y) = B x y := by
  have he := h.skew (u • x) y
  rw [hx,smul_B,smul_B,← mul_sub,star_mul,star_star,h.skew,mul_comm _ u] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (show (u-star u)*(B x y - B (A x) (A y)) = 0 by
    rw [sub_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr hu.symm))).symm

theorem ChartLaw.mixed_orthogonal (h : ChartLaw δ A D) (hu : star u ≠ u)
    {x y : ι → F} (hx : ∀ c : F, A (c • x) = c • A x)
    (hy : ∀ c : F, A (c • y) = star c • A y) : B x y = 0 := by
  have he := h.linear_pair hu hx (u • y)
  rw [hy,B_smul,B_smul,h.linear_pair hu hx] at he
  exact (mul_eq_zero.mp (show (star u-u)*B x y = 0 by rw [sub_mul,he,sub_self])).resolve_left
    (sub_ne_zero.mpr hu)

theorem ChartLaw.twisted_shift (h : ChartLaw δ A D) (hd : δ ≠ 0) (hs : star δ = -δ)
    (hu : star u ≠ u) {y : ι → F} (hy : ∀ c : F, A (c • y) = star c • A y) (c : F) :
    D (c • y) = B (c • y) (c • y) := by
  by_cases hn : B (c • y) (c • y) = 0
  · exact (h.isotropic _ hn).trans hn.symm
  rcases h.dichotomy hd hs hu hn with ⟨_,he⟩|⟨he,_⟩
  · have hm : A (c • y) ≠ 0 := (map_ne_zero_iff _ h.injective).mpr
      (fun hz => hn (by rw [hz,zero_B]))
    apply False.elim
    apply hu
    apply smul_left_injective F hm
    change star u • A (c • y) = u • A (c • y)
    rw [← he u,smul_smul,hy (u*c),star_mul,mul_comm (star c),mul_smul,hy]
  exact he

theorem ChartLaw.orientation [Finite F] (h : ChartLaw δ A D) (hd : δ ≠ 0) (hs : star δ = -δ)
    (hu : star u ≠ u) :
    (∀ x, D x = 0) ∨ (∀ x, D x = B x x) := by
  by_contra! hmix
  obtain ⟨⟨y,hy⟩,⟨x,hx⟩⟩ := hmix
  have hn : B x x ≠ 0 := fun he => hx ((h.isotropic _ he).trans he.symm)
  have hm : B y y ≠ 0 := fun he => hy (h.isotropic _ he)
  obtain ⟨dx,lx⟩ := (h.dichotomy hd hs hu hn).resolve_right (fun hh => hx hh.1)
  obtain ⟨_,ly⟩ := (h.dichotomy hd hs hu hm).resolve_left (fun hh => hy hh.1)
  have ho := h.mixed_orthogonal hu lx ly
  obtain ⟨c,hc⟩ := norm_surj hu (-B x x / B y y) (by rw [star_div₀,star_neg,star_B,star_B])
  have ht : B (c • y) (c • y) = -B x x := by
    rw [smul_B,B_smul,← mul_assoc,hc,div_mul_cancel₀ _ hm]
  have hz : B x (c • y) = 0 := by rw [B_smul,ho,mul_zero]
  have hz' : B (c • y) x = 0 := by rw [← star_B,hz,star_zero]
  have hi : B (x+c • y) (x+c • y) = 0 := by
    rw [add_B,B_add,B_add,hz,hz',ht,add_zero,zero_add,add_neg_cancel]
  have he := h.isotropic _ hi
  rw [h.defect,h.linear_pair hu lx,add_sub_cancel_right,dx,zero_add,
    h.twisted_shift hd hs hu ly,ht,neg_eq_zero] at he
  exact hn he

end GI.Height.OuterBudget.Unitary
