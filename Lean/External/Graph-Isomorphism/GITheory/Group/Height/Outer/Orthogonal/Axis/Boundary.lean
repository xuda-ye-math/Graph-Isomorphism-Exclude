module

public import GITheory.Group.Height.Outer.Orthogonal.Axis.Conjugates
public import GITheory.Group.Height.Outer.Orthogonal.Axis.Pattern
public import GITheory.Group.Height.Outer.Orthogonal.Field.Pair

@[expose] public section

/-!
# Extending pointwise fixation of the affine chart to the boundary

Images of boundary axes are again boundary axes. They have the same
nonopposition hyperplane on the fixed chart, so their defining vectors
are proportional. This determines every conjugate translation group.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal QuadraticMap

variable {F Z T : Type*} [Field F] [AddCommGroup Z] [Module F Z] [Group T]
    [Finite F] [Finite Z] {R : QuadraticForm F Z} (hr : Regular R)
    (q : Omega R →* T) (hk : q.ker ≤ Subgroup.center (Omega R))

include hk

theorem axisRoot_eq_affine (g : Omega R) (hb : (g.val (left F Z)).1.2 ≠ 0) :
    ∃ x, AxisRoot hr q g = affine hr q x := by
  let v := g.val (left F Z)
  let x := v.1.2⁻¹ • v.2
  obtain ⟨c,hc,he⟩ := affine_point hr x
  refine ⟨x,(conj_translations_eq_iff hr q hk g (shift hr x * flip hr)).mpr
    ⟨v.1.2/c,div_ne_zero hb hc,?_⟩⟩
  rw [he,smul_smul,div_mul_cancel₀ _ hc]
  exact as_point v (R := R) (by unfold v; rw [preserve]; simp [form,left]) hb

theorem axisRoot_opp_affine (g : Omega R) (z : Z) :
    Opp (AxisRoot hr q g) (affine hr q z) ↔
      polar (modelQ R) (g.val (left F Z)) (point R z) ≠ 0 := by
  obtain ⟨c,hc,he⟩ := affine_point hr z
  rw [affine,axisRoot_opp_iff hr q hk,he,polar_smul_right,smul_eq_mul,mul_ne_zero_iff,
    and_iff_right hc]

theorem axisRoot_fixed (hq : Function.Surjective q) (a : MulAut T)
    (ht : (translations hr q).map a.toMonoidHom = translations hr q)
    (hf : ∀ x, (affine hr q x).map a.toMonoidHom = affine hr q x)
    (g : Omega R) : (AxisRoot hr q g).map a.toMonoidHom = AxisRoot hr q g := by
  by_cases hg : (g.val (left F Z)).1.2 = 0
  · obtain ⟨h,he⟩ := hq (a (q g))
    have hm : (AxisRoot hr q g).map a.toMonoidHom = AxisRoot hr q h := by
      rw [AxisRoot,map_conj,ht,← he]
      rfl
    have hh : (h.val (left F Z)).1.2 = 0 := by
      have ho := opp_map_iff a (translations hr q) (AxisRoot hr q g)
      rw [ht,hm,translations_opp_iff hr q hk,translations_opp_iff hr q hk] at ho
      exact (not_iff_not.mp ho).mpr hg
    rw [hm]
    apply (conj_translations_eq_iff hr q hk h g).mpr
    apply boundary_proportional hr _ _ _ _ hh hg
    · intro z
      have ho := opp_map_iff a (AxisRoot hr q g) (affine hr q z)
      rw [hm,hf,axisRoot_opp_affine hr q hk,axisRoot_opp_affine hr q hk] at ho
      exact not_iff_not.mp ho
    · exact (map_ne_zero_iff _ h.val.injective).mpr (by simp [left])
    exact (map_ne_zero_iff _ g.val.injective).mpr (by simp [left])
  obtain ⟨x,hx⟩ := axisRoot_eq_affine hr q hk g hg
  rw [hx,hf]

end GI.Height.OuterBudget.Quad
