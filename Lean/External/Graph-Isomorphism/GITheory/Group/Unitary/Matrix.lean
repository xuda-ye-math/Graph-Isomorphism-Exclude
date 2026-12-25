module

public import GITheory.Group.Unitary.Basis

@[expose] public section

/-!
# The standard matrix condition in arbitrary coordinates

The special unitary group is the determinant kernel in the linear
isometry group. Here the underlying space may be in any coordinates.
The comparison is an isomorphism, so it respects central quotients.
-/

namespace GI.Hermitian

open Matrix ClassicalGroup
open scoped commutatorElement
variable {F I V : Type*} [Field F] [DecidableEq I] [Fintype I]
  [AddCommGroup V] [Module F V]

variable (e : V ≃ₗ[F] (I → F))

noncomputable def matrix : (V ≃ₗ[F] V) →* Matrix I I F where
  toFun g := LinearMap.toMatrix' (e.conj g.toLinearMap)
  map_one' := by
    apply Matrix.mulVec_injective
    funext x
    simp [LinearEquiv.conj_apply]
  map_mul' g h := by
    apply Matrix.mulVec_injective
    funext x
    simp [← mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearEquiv.conj_apply]

theorem matrix_apply (g : V ≃ₗ[F] V) (x : V) :
    matrix e g *ᵥ e x = e (g x) := by
  change LinearMap.toMatrix' (e.conj g.toLinearMap) *ᵥ e x = _
  simp [LinearMap.toMatrix'_mulVec,LinearEquiv.conj_apply]

theorem matrix_injective : Function.Injective (matrix e) := by
  intro g h he
  apply LinearEquiv.ext
  intro x
  apply e.injective
  rw [← matrix_apply,← matrix_apply,he]

variable [StarRing F]

theorem unitary_iff (M : Matrix I I F) :
    M ∈ unitaryGroup I F ↔ ∀ x y : I → F,
      pairing starRingAut (M *ᵥ x) (M *ᵥ y) = pairing starRingAut x y := by
  have he (x y : I → F) :
      pairing starRingAut (M *ᵥ x) (M *ᵥ y) =
        (starRingAut ∘ x) ⬝ᵥ ((star M * M) *ᵥ y) := by
    have hw : starRingAut ∘ (M *ᵥ x) = M.map starRingAut *ᵥ (starRingAut ∘ x) :=
      funext ((starRingEnd F).map_mulVec M x)
    rw [pairing,hw,dotProduct_mulVec,vecMul_mulVec,dotProduct_mulVec]
    rfl
  simp only [mem_unitaryGroup_iff',he]
  constructor
  · intro h x y
    rw [h,one_mulVec]
    rfl
  · intro h
    apply Matrix.ext_of_mulVec_single
    intro j
    funext i
    have hs : (starRingAut ∘ (Pi.single i 1 : I → F)) = Pi.single i 1 := by
      funext k
      by_cases hk : k = i <;> simp [hk]
    have hh := h (Pi.single i 1) (Pi.single j 1)
    rw [pairing,hs,single_dotProduct,single_dotProduct,one_mul,one_mul] at hh
    rw [one_mulVec]
    exact hh

noncomputable def isometryGroup : Subgroup (V ≃ₗ[F] V) :=
  isometries fun x y => pairing starRingAut (e x) (e y)

theorem mem_isometry (g : V ≃ₗ[F] V) :
    g ∈ isometryGroup e ↔ matrix e g ∈ unitaryGroup I F := by
  rw [unitary_iff]
  constructor
  · intro h x y
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    rw [matrix_apply,matrix_apply]
    exact h x y
  · intro h x y
    simpa only [matrix_apply] using h (e x) (e y)

noncomputable def special : Subgroup (V ≃ₗ[F] V) :=
  isometryGroup e ⊓ (Matrix.detMonoidHom.comp (matrix e)).ker

theorem derived_le : ⁅isometryGroup e,isometryGroup e⁆ ≤ special e := by
  apply le_inf (Subgroup.commutator_le_self _)
  apply Subgroup.commutator_le.mpr
  intro g _ h _
  let p := Matrix.detMonoidHom.comp (matrix e)
  change p ⁅g,h⁆ = 1
  rw [commutatorElement_def,map_mul,map_mul,map_mul,mul_comm (p g) (p h),
    mul_assoc (p h) (p g),← map_mul p g,mul_inv_cancel,map_one,mul_one,
    ← map_mul,mul_inv_cancel,map_one]

theorem mem_special (g : V ≃ₗ[F] V) :
    g ∈ special e ↔ matrix e g ∈ specialUnitaryGroup I F := by
  rw [special,Subgroup.mem_inf,mem_isometry,mem_specialUnitaryGroup_iff]
  rfl

noncomputable def represent : special e →* specialUnitaryGroup I F :=
  MonoidHom.mk' (fun g => ⟨matrix e g.val,(mem_special e _).mp g.property⟩) (by
    intro g h
    exact Subtype.ext (map_mul (matrix e) g.val h.val))

theorem represent_injective : Function.Injective (represent e) := by
  intro x y he
  apply Subtype.ext
  apply matrix_injective e
  exact congrArg Subtype.val he

theorem represent_surjective : Function.Surjective (represent e) := by
  intro M
  let N : unitaryGroup I F := ⟨M.val,M.property.1⟩
  let g := (e.trans (Matrix.UnitaryGroup.toLinearEquiv N)).trans e.symm
  have hg : matrix e g = M.val := by
    apply Matrix.mulVec_injective
    funext x
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [matrix_apply]
    change e (e.symm (M.val *ᵥ e x)) = _
    rw [e.apply_symm_apply]
  exact ⟨⟨g,(mem_special e g).mpr (hg.symm ▸ M.property)⟩,Subtype.ext hg⟩

noncomputable def matrixEquiv : special e ≃* specialUnitaryGroup I F :=
  MulEquiv.ofBijective _ ⟨represent_injective e,represent_surjective e⟩

end GI.Hermitian
