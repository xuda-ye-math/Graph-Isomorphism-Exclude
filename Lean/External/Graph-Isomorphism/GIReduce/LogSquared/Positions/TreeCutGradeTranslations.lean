module

public import GIReduce.LogSquared.Positions.TreeCutGradeRadical

@[expose] public section

/-!
# Every missed displacement lifts by a pure radical unit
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

theorem pure_unit (a : Aˣ) (ha : a.val • M.point ∈ bandFibre M) :
    ∃ k ∈ (forgetCorrection M).ker, ∀ v : bandFibre M,
      ((correctedAction M).act v k).val = a.val • v.val := by
  obtain ⟨c,hc⟩ := (corrected_one M).1
  have he (v : M.W) : (a*c).val • M.action.act 1 v = a.val • v := by
    rw [Units.val_mul,mul_smul]
    exact congrArg (a.val • ·) (hc v).symm
  exact ⟨realizeCorrection M 1 (a*c) (by rw [he]; exact ha),
    MonoidHom.mem_ker.mpr rfl,fun v => he v.val⟩

variable [Module.Finite F A]

theorem pure_translation {z : M.W} (hz : z ∈ Blocks.Sections.cut M.band) :
    ∃ k ∈ (forgetCorrection M).ker, ∀ v : bandFibre M,
      ((correctedAction M).act v k).val = z + v.val := by
  obtain ⟨a,ha,hb,rfl⟩ := (translation_space M z).mp hz
  let _ := IsArtinianRing.of_finite F A
  have hu : IsUnit (a+1) := by
    rw [add_comm]
    exact (GI.FiniteAlgebra.Radical.nilpotent_of_mem_jacobson ha).isUnit_one_add
  obtain ⟨u,hu⟩ := hu
  have he : u.val • M.point ∈ bandFibre M := by
    change u.val • M.point - M.point ∈ M.band
    rwa [hu,add_smul,one_smul,add_sub_cancel_right]
  obtain ⟨k,hk,ek⟩ := pure_unit M u he
  exact ⟨k,hk,fun v => by rw [ek,hu,add_smul,one_smul,radical_band M ha v]⟩

theorem restore_translation (v w : bandFibre M)
    (he : w.val - v.val ∈ Blocks.Sections.cut M.band) :
    ∃ k ∈ (forgetCorrection M).ker, (correctedAction M).act v k = w := by
  obtain ⟨k,hk,ek⟩ := pure_translation M he
  exact ⟨k,hk,Subtype.ext ((ek v).trans (sub_add_cancel _ _))⟩

end Cut

end Mixed
end GI.LogSquared.Positions
end

