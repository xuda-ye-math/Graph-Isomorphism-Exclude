module

public import GITheory.Group.Symplectic.Plane
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

@[expose] public section

/-!
# Nondegeneracy and duality for the extension-plane pairing
-/

namespace GI.Height.OuterBudget.Symp

open GI.Symplectic

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {ℓ : E →ₗ[F] F}

def form (ℓ : E →ₗ[F] F) : LinearMap.BilinForm F (E × E) where
  toFun x := { toFun := pair ℓ x
               map_add' := pair_add ℓ x
               map_smul' := fun c y => pair_smul ℓ x y c }
  map_add' x y := LinearMap.ext (fun z => add_pair ℓ x y z)
  map_smul' c x := LinearMap.ext (fun z => smul_pair ℓ x z c)

@[simp] theorem form_apply (x y : E × E) : form ℓ x y = pair ℓ x y := rfl

theorem pair_nonzero (hℓ : ℓ 1 = 1) {v : E × E} (hv : v ≠ 0) : ∃ w, pair ℓ v w = 1 := by
  obtain ⟨x,y⟩ := v
  by_cases hx : x = 0
  · have hy : y ≠ 0 := fun e => hv (by rw [e,hx]; rfl)
    exact ⟨(y⁻¹,0),by simp [pair,hy,hℓ]⟩
  exact ⟨(0,-x⁻¹),by simp [pair,hx,hℓ]⟩

theorem form_refl (ℓ : E →ₗ[F] F) : (form ℓ).IsRefl := by
  intro x y h
  rw [form_apply,pair_skew,← form_apply,h,neg_zero]

theorem form_nondeg (hℓ : ℓ 1 = 1) : (form ℓ).Nondegenerate := by
  have h (v : E × E) (hv : ∀ w, form ℓ v w = 0) : v = 0 := by
    by_contra hn
    obtain ⟨w,hw⟩ := pair_nonzero hℓ hn
    exact one_ne_zero (hw.symm.trans (hv w))
  exact ⟨h,fun v hv => h v (fun w => form_refl ℓ w v (hv w))⟩

theorem represents [Finite E] (hℓ : ℓ 1 = 1) (φ : (E × E) →ₗ[F] F) :
    ∃ v : E × E, ∀ w, φ w = pair ℓ v w := by
  let _ := Module.Finite.of_finite (R := F) (M := E × E)
  obtain ⟨v,hv⟩ := ((form ℓ).toDual (form_nondeg hℓ)).surjective φ
  exact ⟨v,fun w => congrArg (fun f => f w) hv.symm⟩

end GI.Height.OuterBudget.Symp
