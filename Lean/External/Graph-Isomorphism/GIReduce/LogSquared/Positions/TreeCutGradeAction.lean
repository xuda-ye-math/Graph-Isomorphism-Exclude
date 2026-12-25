module

public import GIReduce.LogSquared.Positions.TreeCutGradeGroup

@[expose] public section

/-!
# A right action on the actual affine fibre with the original label retained
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport Blocks.Sections
variable {A F G : Type} [Ring A] [Field F] [Group G] [Algebra F A]
    (M : Layer A F G)
variable [Finite F] [Finite G]

def correctedGroup : Subgroup (G × Equiv.Perm M.W) where
  __ := correctedMonoid M
  inv_mem' := by
    let _ : Finite M.W := Module.finite_of_finite F
    intro a ha
    change a⁻¹ ∈ correctedMonoid M
    rw [← one_mul a⁻¹,← pow_one a,← pow_orderOf_eq_one a,← pow_sub a (orderOf_pos a)]
    exact pow_mem ha _

def forgetCorrection := (MonoidHom.fst G (Equiv.Perm M.W)).comp (correctedGroup M).subtype

def correctedAction : RightAction (correctedGroup M) (bandFibre M) where
  act v g := ⟨g.val.2.symm v.val,keeps_band M g.property v.property⟩
  act_one _ := rfl
  act_mul _ _ _ := rfl

def byUnit (g : G) (a : Aˣ) : Equiv.Perm M.W where
  toFun v := a.val • M.action.act g v
  invFun v := (M.action.act g).symm ((a⁻¹).val • v)
  left_inv v := by simp only [← mul_smul,Units.inv_mul,one_smul,LinearEquiv.symm_apply_apply]
  right_inv v := by simp only [LinearEquiv.apply_symm_apply,← mul_smul,Units.mul_inv,one_smul]

def realizeCorrection (g : G) (a : Aˣ) (h : a.val • M.action.act g M.point ∈ bandFibre M) :
    correctedGroup M :=
  ⟨(g,(byUnit M g a).symm),⟨a,fun _ => rfl⟩,h⟩

def bandPoint : bandFibre M := ⟨M.point,by
  change M.point - M.point ∈ M.band
  rw [sub_self]
  exact M.band.zero_mem⟩

theorem corrected_iff (w : bandFibre M) (g : G) :
    (∃ h, forgetCorrection M h = g ∧ (correctedAction M).act (bandPoint M) h = w) ↔
      ∃ a : Aˣ, a.val • M.action.act g M.point = w.val := by
  constructor
  · rintro ⟨h,rfl,he⟩
    obtain ⟨a,ha⟩ := h.property.1
    exact ⟨a,(ha M.point).symm.trans (congrArg Subtype.val he)⟩
  rintro ⟨a,ha⟩
  exact ⟨realizeCorrection M g a (ha.symm ▸ w.property),rfl,Subtype.ext ha⟩

end Cut

end Mixed
end GI.LogSquared.Positions
end

