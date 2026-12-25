module

public import GITheory.Group.Symplectic.Coordinates

@[expose] public section

/-!
# Equivalence with the matrix symplectic group

The proof works over every finite extension, with any choice of
functional and basis used to construct the dual coordinates.
-/

namespace GI.Symplectic

open Matrix

variable {F E ι : Type*} [Field F] [Field E] [Algebra F E] [Fintype ι] [DecidableEq ι]

theorem preserves_iff (M : Matrix (ι ⊕ ι) (ι ⊕ ι) F) :
    M ∈ symplecticGroup ι F ↔ ∀ x y, (M *ᵥ x) ⬝ᵥ (J ι F *ᵥ (M *ᵥ y)) =
      x ⬝ᵥ (J ι F *ᵥ y) := by
  have he (x y : ι ⊕ ι → F) :
      (M *ᵥ x) ⬝ᵥ (J ι F *ᵥ (M *ᵥ y)) = x ⬝ᵥ ((Mᵀ * J ι F * M) *ᵥ y) := by
    rw [← vecMul_transpose,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,mul_assoc]
  simp only [SymplecticGroup.mem_iff',he]
  constructor
  · intro h x y
    rw [h]
  · intro h
    apply Matrix.ext_of_mulVec_single
    intro j
    funext i
    simpa only [single_dotProduct,one_mul] using h (Pi.single i 1) (Pi.single j 1)

variable [Finite E] (b : Module.Basis ι F E) {ℓ : E →ₗ[F] F} (hl : ℓ 1 = 1)

noncomputable def mat (g : Sp ℓ) : Matrix (ι ⊕ ι) (ι ⊕ ι) F :=
  LinearMap.toMatrix' ((coords b hl).conj g.val.toLinearMap)

theorem mat_apply (g : Sp ℓ) (x : E × E) :
    mat b hl g *ᵥ coords b hl x = coords b hl (g.val x) := by
  simp [mat,LinearMap.toMatrix'_mulVec,LinearEquiv.conj_apply]

theorem mat_mem (g : Sp ℓ) : mat b hl g ∈ symplecticGroup ι F := by
  apply (preserves_iff _).mpr
  intro x y
  obtain ⟨x,rfl⟩ := (coords b hl).surjective x
  obtain ⟨y,rfl⟩ := (coords b hl).surjective y
  rw [mat_apply,mat_apply,standard,standard,preserve]

theorem mat_ext {M N : Matrix (ι ⊕ ι) (ι ⊕ ι) F}
    (h : ∀ x, M *ᵥ coords b hl x = N *ᵥ coords b hl x) : M = N := by
  apply Matrix.ext_of_mulVec_single
  intro j
  obtain ⟨x,hx⟩ := (coords b hl).surjective (Pi.single j 1)
  rw [← hx,h]

noncomputable def represent : Sp ℓ →* symplecticGroup ι F :=
  MonoidHom.mk' (fun g => ⟨mat b hl g,mat_mem b hl g⟩) (by
    intro g h
    apply Subtype.ext
    change mat b hl (g*h) = mat b hl g * mat b hl h
    apply mat_ext b hl
    intro x
    rw [← mulVec_mulVec,mat_apply,mat_apply,mat_apply,mul_apply])

theorem represent_injective : Function.Injective (represent b hl) := by
  intro g h he
  have he' : mat b hl g = mat b hl h := congrArg Subtype.val he
  apply ext
  intro x
  apply (coords b hl).injective
  rw [← mat_apply,← mat_apply,he']

noncomputable def action (M : symplecticGroup ι F) : (E × E) →ₗ[F] (E × E) :=
  (coords b hl).symm.conj (Matrix.toLin' M.val)

theorem action_apply (M : symplecticGroup ι F) (x : E × E) :
    coords b hl (action b hl M x) = M.val *ᵥ coords b hl x := by
  simp [action,LinearEquiv.conj_apply]

theorem action_bijective (M : symplecticGroup ι F) :
    Function.Bijective (action b hl M) := by
  have hi (x : E × E) : action b hl M⁻¹ (action b hl M x) = x := by
    apply (coords b hl).injective
    rw [action_apply,action_apply,mulVec_mulVec]
    have he : M⁻¹.val * M.val = 1 := congrArg Subtype.val (inv_mul_cancel M)
    rw [he,one_mulVec]
  have h := Function.LeftInverse.injective hi
  exact ⟨h,Finite.surjective_of_injective h⟩

theorem represent_surjective : Function.Surjective (represent b hl) := by
  intro M
  let g := LinearEquiv.ofBijective _ (action_bijective b hl M)
  have hg : g ∈ Sp ℓ := by
    intro x y
    change pair ℓ (action b hl M x) (action b hl M y) = _
    rw [← standard b hl,← standard b hl x,action_apply,action_apply]
    exact (preserves_iff _).mp M.property _ _
  refine ⟨⟨g,hg⟩,Subtype.ext ?_⟩
  apply mat_ext b hl
  intro x
  change mat b hl ⟨g,hg⟩ *ᵥ coords b hl x = _
  rw [mat_apply]
  exact action_apply b hl M x

noncomputable def matrixEquiv : Sp ℓ ≃* symplecticGroup ι F :=
  MulEquiv.ofBijective (represent b hl) ⟨represent_injective b hl,represent_surjective b hl⟩

end GI.Symplectic
