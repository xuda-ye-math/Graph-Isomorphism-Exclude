module

public import GIReduce.LogSquared.Positions.TreeCutGradeJoint

@[expose] public section

/-!
# The group of labels with a correcting unit on the aligned fibre
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport Blocks.Sections
variable {A F G : Type} [Ring A] [Field F] [Group G] [Algebra F A]
    (M : Layer A F G)

abbrev bandFibre := {w : M.W | w - M.point ∈ M.band}

def correctedSet : Set (G × Equiv.Perm M.W) := {r |
  (∃ a : Aˣ, ∀ v, r.2.symm v = a.val • M.action.act r.1 v) ∧
    r.2.symm M.point ∈ bandFibre M}

theorem corrected_one : 1 ∈ correctedSet M := by
  obtain ⟨a,ha⟩ := M.action.unit 1 1
  refine ⟨⟨a,fun v => ?_⟩,?_⟩
  · obtain ⟨w,rfl⟩ := (M.action.act 1).surjective v
    rw [one_mul] at ha
    exact ha w
  · change M.point - M.point ∈ M.band
    rw [sub_self]
    exact M.band.zero_mem

theorem keeps_band {r : G × Equiv.Perm M.W} (h : r ∈ correctedSet M)
    {v : M.W} (hv : v ∈ bandFibre M) : r.2.symm v ∈ bandFibre M := by
  obtain ⟨⟨a,ha⟩,hp⟩ := h
  change r.2.symm v - M.point ∈ M.band
  have he : M.action.act r.1 (v - M.point) ∈ M.band :=
    (M.stable r.1).le ⟨_,hv,rfl⟩
  have hd : r.2.symm v - r.2.symm M.point ∈ M.band := by
    rw [ha,ha,← smul_sub,← map_sub]
    exact M.band.smul_mem _ he
  rw [← sub_add_sub_cancel (r.2.symm v) (r.2.symm M.point) M.point]
  exact M.band.add_mem hd hp

def correctedMonoid : Submonoid (G × Equiv.Perm M.W) where
  carrier := correctedSet M
  one_mem' := corrected_one M
  mul_mem' := by
    intro r s hr hs
    refine ⟨?_,keeps_band M hs hr.2⟩
    obtain ⟨a,ha⟩ := hr.1
    obtain ⟨b,hb⟩ := hs.1
    obtain ⟨c,hc⟩ := M.action.unit r.1 s.1
    refine ⟨b * Units.map (M.action.twist s.1).toRingHom.toMonoidHom a * c⁻¹,fun v => ?_⟩
    change s.2.symm (r.2.symm v) =
      ((b.val * M.action.twist s.1 a.val) * (c⁻¹).val) • M.action.act (r.1*s.1) v
    rw [ha,hb,M.action.compatible,hc,← mul_smul,← mul_smul,mul_assoc _ _ c.val,Units.inv_mul,mul_one]

end Cut

end Mixed
end GI.LogSquared.Positions
end

