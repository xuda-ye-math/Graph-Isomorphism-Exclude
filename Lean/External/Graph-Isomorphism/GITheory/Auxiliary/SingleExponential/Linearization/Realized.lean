module

public import GITheory.Auxiliary.SingleExponential.Linearization.AffineAction
public import GITheory.Auxiliary.SingleExponential.Linearization.LabelsOver

@[expose] public section

/-!
# The full kernel on the form space

A motion over the identity acts on both coordinates by conjugation.
Its matrix is a coefficient matrix. Every coefficient unit occurs
because unit lifting is surjective on matched pairs.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Auxiliary.Radical.Layer

open Module MulOpposite GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Linearization

variable {F M G : Type*} [Field F] [Ring M] [Algebra F M] [Group G]
    {L : Layer F M}

namespace Lifts

variable (S : L.Lifts G) (s : L.Section) (w : L.V)


theorem group_internal {g : S.group} (hg : S.label g = 1) : L.internal (S.motion g) := by
  have e := S.group_valid g
  rwa [hg,S.kernel] at e

theorem group_member {g : S.group} (hg : S.label g = 1) :
    (L.image (S.motion g)).val ∈ L.base :=
  L.member (S.group_internal hg)

def kernelValue {g : S.group} (hg : S.label g = 1) : L.base :=
  ⟨_,S.group_member hg⟩

theorem kernel_twist {g : S.group} (hg : S.label g = 1) (c : L.base) :
    S.kernelValue hg * S.twist g c = c * S.kernelValue hg := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul,S.twist_apply,Subalgebra.coe_mul]
  let p := L.image (S.motion g)
  change p.val * ((p⁻¹).val * c.val * p.val) = c.val * p.val
  rw [← mul_assoc,← mul_assoc,Units.mul_inv,one_mul]

theorem kernel_linear {g : S.group} (hg : S.label g = 1) (v : L.V) :
    s.actions.left (S.kernelValue hg) (L.act (S.motion g) v) = s.actions.post (S.kernelValue hg) v := by
  have h : L.read (L.coeff (S.motion g) (S.group_internal hg)) = S.kernelValue hg := rfl
  rw [← h,s.left_read,s.post_read,L.clear]

variable [Finite M] (hw : L.linear w = L.delta)

theorem kernel_matrix {g : S.group} (hg : S.label g = 1) :
    ((S.action s w hw).matrix g).val = s.augmented.coeff (S.kernelValue hg) := by
  apply (S.action s w hw).kernel _ _ rfl
  rintro ⟨c,v⟩
  change s.augmented.left (S.kernelValue hg) (S.total s w g (c,v)) = _
  rw [total_pair,hg,S.shift_one w hw,map_zero,add_zero,s.augmented_left,s.augmented_post,
    S.kernel_twist,S.kernel_linear]

def over : (S.action s w hw).Over G where
  label := S.label
  picked := S.picked
  projects := S.picked_label
  kernel _ h := ⟨_,(S.kernel_matrix s w hw h).symm⟩
  onto p hp := by
    obtain ⟨g,hg,e⟩ := L.liftable p hp
    exact ⟨⟨(1,g),(S.kernel g).mpr hg⟩,rfl,e⟩

end Lifts

end GI.Auxiliary.Radical.Layer
