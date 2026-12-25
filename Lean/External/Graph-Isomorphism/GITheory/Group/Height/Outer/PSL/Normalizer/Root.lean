module

public import GITheory.Group.Height.Outer.PSL.Normalizer.Conjugation

@[expose] public section

/-!
# Reading a root in a chosen basis

The coordinate change takes a transvection written with a basis vector
and its dual coordinate to the corresponding elementary matrix.
-/

namespace GI.Height.OuterBudget.Projective

open Matrix Matrix.SpecialLinearGroup GI.LinearRoot

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

noncomputable def basisConj (B : Module.Basis ι F (ι → F)) : GL ι F :=
  GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv B.equivFun)

theorem basisConj_apply (B : Module.Basis ι F (ι → F)) (v : ι → F) :
    (basisConj B).val *ᵥ v = B.equivFun v := by
  change (GeneralLinearGroup.toLin (basisConj B)).val v = _
  rw [basisConj,MulEquiv.apply_symm_apply]
  rfl

theorem basisConj_root (B : Module.Basis ι F (ι → F)) (g : SpecialLinearGroup ι F)
    {i j : ι} (hij : i ≠ j) (c : F)
    (h : ∀ t : ι → F, g • t = t + (c * B.repr t j) • B i) :
    glConj (basisConj B) (proj ι F g) =
      proj ι F (SpecialLinearGroup.transvection hij c) := by
  rw [glConj_proj]
  apply congrArg (proj ι F)
  apply toGL_injective
  rw [glSpecial_toGL,mul_inv_eq_iff_eq_mul]
  apply Units.ext
  simp only [Units.val_mul,coe_GL_coe_matrix]
  apply Matrix.mulVec_injective
  funext v k
  rw [← mulVec_mulVec,← mulVec_mulVec,basisConj_apply,basisConj_apply]
  change B.equivFun (g • v) k = (SpecialLinearGroup.transvection hij c • B.equivFun v) k
  rw [h,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    B.equivFun_self,root_apply,B.equivFun_apply]
  by_cases hk : i = k
  · subst k
    simp
  · simp [hk,Ne.symm hk]

end GI.Height.OuterBudget.Projective
