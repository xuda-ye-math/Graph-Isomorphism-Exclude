module

public import GITheory.Group.Height.Outer.PSp.Geometry.Chart

@[expose] public section

/-!
# Normalized image coordinates

Transport a coordinate hyperplane for each axis through the given map.
The image of the all-ones vector avoids each transported hyperplane and
therefore determines the scale of the corresponding linear form.
-/

namespace GI.Height.OuterBudget.Symp.Planes

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] {f : V → V}

theorem coordinates (h : Planes F f) [Finite ι] (B : Module.Basis ι F V) :
    ∃ L : V →ₗ[F] ι → F, (∀ x i, L (f x) i = 0 ↔ B.equivFun x i = 0) ∧
      L (f (B.equivFun.symm 1)) = 1 := by
  have hc (i : ι) : ∃ ψ : V →ₗ[F] F, ∀ x, ψ (f x) = 0 ↔ B.equivFun x i = 0 :=
    h ((LinearMap.proj i).comp B.equivFun.toLinearMap)
  choose ψ hψ using hc
  let u := f (B.equivFun.symm 1)
  have hn (i : ι) : ψ i u ≠ 0 := by
    unfold u
    rw [Ne,hψ,B.equivFun.apply_symm_apply,Pi.one_apply]
    exact one_ne_zero
  refine ⟨LinearMap.pi (fun i => (ψ i u)⁻¹ • ψ i),?_,?_⟩
  · intro x i
    change (ψ i u)⁻¹ * ψ i (f x) = 0 ↔ _
    rw [mul_eq_zero,or_iff_right (inv_ne_zero (hn i)),hψ]
  · funext i
    exact inv_mul_cancel₀ (hn i)

theorem transport (h : Planes F f) (B C : V ≃ₗ[F] ι → F) :
    Planes F (fun x => C (f (B.symm x))) := by
  intro φ
  obtain ⟨ψ,hψ⟩ := h (φ.comp B.toLinearMap)
  refine ⟨ψ.comp C.symm.toLinearMap,fun x => ?_⟩
  change ψ (C.symm (C (f (B.symm x)))) = 0 ↔ φ x = 0
  rw [C.symm_apply_apply,hψ,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,B.apply_symm_apply]

end GI.Height.OuterBudget.Symp.Planes
