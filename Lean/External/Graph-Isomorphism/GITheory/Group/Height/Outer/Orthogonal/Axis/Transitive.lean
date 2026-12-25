module

public import GITheory.Group.Height.Outer.Orthogonal.Axis.Chart
public import GITheory.Group.Height.Outer.Orthogonal.Translations
public import GITheory.Group.Height.Outer.Orthogonal.Recognize.Translation

@[expose] public section

/-!
# Singular lines and ordered opposite pairs

Move a line into the affine chart and apply a translation to obtain
transitivity. After the first line is placed, opposition says exactly
that the second belongs to the chart, so one more translation suffices.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal QuadraticMap

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z] [Finite F] [Finite Z]
    {R : QuadraticForm F Z} (hr : Regular R)

include hr

theorem from_right (e : Model F Z) (he : e ≠ 0) (hq : form R e = 0) :
    ∃ g : Omega R, ∃ c : F, c ≠ 0 ∧ e = c • g.val (right F Z) := by
  obtain ⟨g,hg⟩ := move_to_chart hr e he
  let x := (g.val e).1.2⁻¹ • (g.val e).2
  refine ⟨g⁻¹ * shift hr x,(g.val e).1.2,hg,g.val.injective ?_⟩
  rw [map_smul,← mul_apply,mul_inv_cancel_left,shift_right]
  exact as_point _ ((preserve g e).trans hq) hg

theorem transitive (e : Model F Z) (he : e ≠ 0) (hq : form R e = 0) :
    ∃ g : Omega R, ∃ c : F, c ≠ 0 ∧ e = c • g.val (left F Z) := by
  obtain ⟨g,c,hc,he'⟩ := from_right hr e he hq
  obtain ⟨h,d,hd,hl⟩ := from_right hr (left F Z) (by simp [left]) (by simp [form,left])
  refine ⟨g*h⁻¹,c/d,div_ne_zero hc hd,?_⟩
  rw [hl,map_smul,← mul_apply,inv_mul_cancel_right,smul_smul,div_mul_cancel₀ _ hd,← he']

theorem pair_transitive (e f : Model F Z) (hqe : form R e = 0) (hqf : form R f = 0)
    (hp : polar (modelQ R) e f ≠ 0) :
    ∃ g : Omega R, ∃ c d : F, c ≠ 0 ∧ d ≠ 0 ∧
      e = c • g.val (left F Z) ∧ f = d • g.val (right F Z) := by
  have he : e ≠ 0 := fun h => hp (by simp [h])
  obtain ⟨g,c,hc,he'⟩ := transitive hr e he hqe
  obtain ⟨v,rfl⟩ := g.val.surjective f
  have hb : v.1.2 ≠ 0 := by
    intro h
    rw [he',polar_smul_left,Recognize.polar_preserve,Recognize.left_pair,h,smul_zero] at hp
    exact hp rfl
  rw [preserve] at hqf
  refine ⟨g * shift hr (v.1.2⁻¹ • v.2),c,v.1.2,hc,hb,?_,?_⟩
  · rw [mul_apply,shift_left,← he']
  rw [mul_apply,shift_right,← map_smul,← as_point v hqf hb]

end GI.Height.OuterBudget.Quad
