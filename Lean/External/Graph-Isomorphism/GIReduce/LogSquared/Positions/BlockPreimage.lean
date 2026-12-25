module

public import GIReduce.LogSquared.Positions.BlockTransport
public import GIReduce.LogSquared.Positions.BlockLock

@[expose] public section

/-!
# The recursive group is the full preimage of the block and center stabilizer
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Discrepancy
variable {F H I : Type} [Field F] [Group H]
variable (D : Centers F H I) (i j : I)

variable {L : Type} [Group L] (π : L →* H)

def upstairs := (lock D i).comap π

theorem upstairs_kernel : π.ker ≤ upstairs D i π := by
  intro g hg
  change π g ∈ lock D i
  rw [MonoidHom.mem_ker.mp hg]
  exact Subgroup.one_mem _

variable [DecidableEq I]

theorem upstairs_iff {t : L} (ht : D.W.act i (π t) = j) (g : L) :
    g*t⁻¹ ∈ upstairs D i π ↔ readArrow D i j (π g) = readArrow D i j (π t) := by
  rw [arrow_coset D i j ht,mem_rightSet,upstairs,Subgroup.mem_comap,map_mul,map_inv]

theorem move_back {X : Type} (ρ : RightAction L X) (x y : X) (t g : L)
    (ht : D.W.act i (π t) = j) :
    readArrow D i j (π g) = readArrow D i j (π t) ∧ ρ.act x g = y ↔
      ∃ h : upstairs D i π, h.val*t = g ∧ ρ.act x h.val = ρ.act y t⁻¹ := by
  rw [← upstairs_iff D i j π ht g]
  constructor
  · rintro ⟨hm,he⟩
    exact ⟨⟨_,hm⟩,inv_mul_cancel_right _ _,by
      change ρ.act x (g*t⁻¹) = _
      rw [ρ.act_mul,he]⟩
  · rintro ⟨h,rfl,he⟩
    rw [mul_inv_cancel_right,ρ.act_mul,he,ρ.inv_act]
    exact ⟨h.property,rfl⟩

end Blocks

end Mixed
end GI.LogSquared.Positions
end

