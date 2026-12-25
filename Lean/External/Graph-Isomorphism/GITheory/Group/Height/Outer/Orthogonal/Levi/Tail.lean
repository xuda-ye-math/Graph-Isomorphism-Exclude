module

public import GITheory.Group.Height.Outer.Orthogonal.Levi.Layer

@[expose] public section

/-!
# Middle coordinates of an ordered or reversed pair stabilizer

Both actions send the hyperbolic plane into itself. Projection to
the complementary quotient therefore gives an invertible linear map.
-/

namespace GI.Height.OuterBudget.Quad.Levi

open GI.Orthogonal QuadraticMap

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]
    {R : QuadraticForm F Z}

theorem end_layer (g : Omega R) (hl : (g.val (left F Z)).2 = 0)
    (hr : (g.val (right F Z)).2 = 0) (v : Model F Z) :
    (g.val v).2 = layer g v.2 := by
  have h : v = v.1.1 • left F Z + v.1.2 • right F Z + ((0,0),v.2) := by
    simp [left,right,Prod.ext_iff]
  conv_lhs => rw [h]
  simp only [map_add, map_smul, Prod.snd_add, Prod.smul_snd, hl, hr, smul_zero, zero_add]
  rfl

theorem scaled_layer [Finite Z] (g : Omega R) (hl : (g.val (left F Z)).2 = 0)
    (hr : (g.val (right F Z)).2 = 0) {a : F} (ha : a ≠ 0) :
    ∃ A : Z ≃ₗ[F] Z, ∀ x, A x = a • layer g x := by
  let L := a • layer g
  have hs : Function.Surjective L := by
    intro y
    obtain ⟨v,hv⟩ := g.val.surjective ((0,0),a⁻¹ • y)
    refine ⟨v.2,?_⟩
    change a • layer g v.2 = y
    rw [← end_layer g hl hr, hv]
    exact smul_inv_smul₀ ha y
  exact ⟨LinearEquiv.ofBijective L ⟨Finite.injective_iff_surjective.mpr hs,hs⟩,fun _ => rfl⟩

theorem layer_preserve {g : Omega R} {a : F} (ha : a ≠ 0)
    (hl : g.val (left F Z) = a • left F Z) (x : Z) : R (layer g x) = R x := by
  have h := Recognize.polar_preserve g (left F Z) ((0,0),x)
  rw [hl,polar_smul_left,Recognize.left_pair,Recognize.left_pair,smul_eq_mul] at h
  have he := (mul_eq_zero.mp (show _ = (0 : F) from h)).resolve_left ha
  have hc := preserve g ((0,0),x)
  simpa [form, he, layer_apply] using hc

theorem normalized_point {u : Model F Z} {x : Z} {a : F} (ha : a ≠ 0)
    (hu : form R u = 0) (hb : u.1.2 = a) (he : u.2 = a • x) :
    u = a • point R x := by
  refine Prod.ext (Prod.ext ?_ ?_) he
  · rw [form,hb,he,QuadraticMap.map_smul,smul_eq_mul] at hu
    change u.1.1 = a * (-R x)
    apply mul_right_cancel₀ ha
    linear_combination hu
  simpa [point] using hb

end GI.Height.OuterBudget.Quad.Levi
