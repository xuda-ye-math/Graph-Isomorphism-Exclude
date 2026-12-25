module

public import GITheory.LogSquared.Classical.OutputLines
public import GITheory.LogSquared.Classical.Variance

@[expose] public section

/-!
# Recovery of the two factor lines by contraction
-/

namespace GI.LogSquared.Classical.Twist.Data
open GI.FiniteAlgebra Natural Module Submodule TensorProduct

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

variable {x y u v : V}

theorem pure_nonzero (hx : x ≠ 0) (hy : y ≠ 0) : x ⊗ₜ[E] y ≠ 0 := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one E hx
  intro he
  have h := congrArg (fun z => TensorProduct.lid E V
    (TensorProduct.map f (LinearMap.id (R := E) (M := V)) z)) he
  exact hy (by simpa [hf] using h)

theorem left_factor (hx : x ≠ 0) (hy : y ≠ 0)
    (he : E ∙ (x ⊗ₜ[E] y) = E ∙ (u ⊗ₜ[E] v)) : E ∙ x = E ∙ u := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one E hy
  let g := (TensorProduct.rid E V).toLinearMap.comp
    (TensorProduct.map (LinearMap.id (R := E) (M := V)) f)
  have h := congrArg (Submodule.map g) he
  simp only [map_span,Set.image_singleton,g,LinearMap.comp_apply,TensorProduct.map_tmul,
    LinearMap.id_apply,LinearEquiv.coe_coe,rid_tmul,hf,one_smul] at h
  have hn : f v ≠ 0 := by
    intro hz
    rw [hz,zero_smul,span_zero_singleton] at h
    exact hx (span_singleton_eq_bot.mp h)
  exact h.trans (span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hn) u)

theorem right_factor (hx : x ≠ 0) (hy : y ≠ 0)
    (he : E ∙ (x ⊗ₜ[E] y) = E ∙ (u ⊗ₜ[E] v)) : E ∙ y = E ∙ v := by
  have h := congrArg (Submodule.map (TensorProduct.comm E V V).toLinearMap) he
  rw [map_span,map_span,Set.image_singleton,Set.image_singleton] at h
  exact left_factor hy hx h

theorem pure_line (hx : E ∙ x = E ∙ u) (hy : E ∙ y = E ∙ v) :
    E ∙ (x ⊗ₜ[E] y) = E ∙ (u ⊗ₜ[E] v) := by
  obtain ⟨a,rfl⟩ := span_singleton_eq_span_singleton.mp hx
  obtain ⟨b,rfl⟩ := span_singleton_eq_span_singleton.mp hy
  apply span_singleton_eq_span_singleton.mpr
  exact ⟨a*b,(smul_tmul_smul (a : E) (b : E) x y).symm⟩

end GI.LogSquared.Classical.Twist.Data

