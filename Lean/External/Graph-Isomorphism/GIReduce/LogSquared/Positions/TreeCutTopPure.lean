module

public import GIReduce.LogSquared.Positions.TreeCutTopAction

@[expose] public section

/-!
# Identify the pure transformations exactly in the projected coordinates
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
variable (o : Origin M)
variable (l : OriginLift M o)

def allowed : Ideal A where
  carrier := {a | a • M.point ∈ M.band}
  zero_mem' := by change (0 : A) • M.point ∈ M.band; rw [zero_smul]; exact M.band.zero_mem
  add_mem' := by
    intro a b ha hb
    change (a+b) • M.point ∈ M.band
    rw [add_smul]
    exact M.band.add_mem ha hb
  smul_mem' a b hb := by
    change (a*b) • M.point ∈ M.band
    rw [mul_smul]
    exact M.band.smul_mem a hb

omit [Finite F] [Finite G] in
theorem allow_unit (a : Aˣ) :
    a.val - 1 ∈ allowed M ↔ a.val • M.point ∈ bandFibre M := by
  change (a.val - 1) • M.point ∈ M.band ↔ a.val • M.point - M.point ∈ M.band
  rw [sub_smul,one_smul]

theorem kernel_unit {k : correctedGroup M} (hk : k ∈ (forgetCorrection M).ker) :
    ∃ a : Aˣ, a.val - 1 ∈ allowed M ∧
      ∀ v : bandFibre M, ((correctedAction M).act v k).val = a.val • v.val := by
  obtain ⟨c,hc⟩ := (corrected_one M).1
  obtain ⟨a,ha⟩ := k.property.1
  have he : k.val.1 = 1 := MonoidHom.mem_ker.mp hk
  have eq (v : bandFibre M) : ((correctedAction M).act v k).val = (a*c⁻¹).val • v.val := by
    have h : v.val = c.val • M.action.act 1 v.val := hc v.val
    change k.val.2.symm v.val = _
    rw [ha,he,Units.val_mul,mul_smul,show (c⁻¹).val • v.val = M.action.act 1 v.val from
      by conv_lhs => rw [h,← mul_smul,Units.inv_mul,one_smul]]
  refine ⟨a*c⁻¹,(allow_unit M _).mpr ?_,eq⟩
  exact (eq (bandPoint M)) ▸ ((correctedAction M).act (bandPoint M) k).property

theorem top_pure (a : Aˣ) (k : correctedGroup M)
    (hk : ∀ v : bandFibre M, ((correctedAction M).act v k).val = a.val • v.val)
    (x : bandImage M) : (topAction M o l).act x k = a.val • x := by
  obtain ⟨v,rfl⟩ := top_onto M o x
  change topMove M o l (topRead M o v) k = _
  rw [top_move_read,topRead,hk,map_smul]
  rfl

end Cut

end Mixed
end GI.LogSquared.Positions
end

