module

public import GITheory.Group.Height.Outer.PSL.Field.Root
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

@[expose] public section

/-!
# General linear conjugation on the projective special linear group

Conjugation preserves the determinant kernel. Passing through that kernel
gives the action on the special linear group, then on its central quotient.
-/

namespace GI.Height.OuterBudget.Projective

open Matrix Matrix.SpecialLinearGroup GI.LinearRoot

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

def centralAction : MulAut (SpecialLinearGroup ι F) →* MulAut (ProjectiveSpecialLinearGroup ι F) where
  toFun e := QuotientGroup.congr _ _ e (Subgroup.map_center_eq e)
  map_one' := by
    apply MulEquiv.ext
    intro x
    obtain ⟨g,rfl⟩ := proj_surj x
    rfl
  map_mul' e f := by
    apply MulEquiv.ext
    intro x
    obtain ⟨g,rfl⟩ := proj_surj x
    rfl

theorem centralAction_proj (e : MulAut (SpecialLinearGroup ι F)) (x : SpecialLinearGroup ι F) :
    centralAction e (proj ι F x) = proj ι F (e x) := rfl

def glSpecial : GL ι F →* MulAut (SpecialLinearGroup ι F) :=
  (MulAut.congr toGLKerEquiv.symm).toMonoidHom.comp MulAut.conjNormal

theorem glSpecial_toGL (g : GL ι F) (x : SpecialLinearGroup ι F) :
    toGL (glSpecial g x) = g * toGL x * g⁻¹ := by
  change (toGLKerEquiv (toGLKerEquiv.symm
    (MulAut.conjNormal g (toGLKerEquiv x)))).val = _
  rw [MulEquiv.apply_symm_apply,MulAut.conjNormal_apply]
  rfl

theorem glSpecial_val (g : GL ι F) (x : SpecialLinearGroup ι F) :
    (glSpecial g x).val = g.val * x.val * g⁻¹.val :=
  congrArg Units.val (glSpecial_toGL g x)

def glConj : GL ι F →* MulAut (ProjectiveSpecialLinearGroup ι F) :=
  centralAction.comp glSpecial

theorem glConj_proj (g : GL ι F) (x : SpecialLinearGroup ι F) :
    glConj g (proj ι F x) = proj ι F (glSpecial g x) := rfl

theorem glConj_toGL (x : SpecialLinearGroup ι F) :
    glConj (toGL x) = MulAut.conj (proj ι F x) := by
  apply MulEquiv.ext
  intro y
  obtain ⟨z,rfl⟩ := proj_surj y
  rw [glConj_proj,MulAut.conj_apply,← map_inv,← map_mul,← map_mul]
  apply congrArg (proj ι F)
  apply toGL_injective
  rw [glSpecial_toGL,map_mul,map_mul,map_inv]

end GI.Height.OuterBudget.Projective
