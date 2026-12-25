module

public import GIReduce.LogSquared.Coordinates.RowObserved
public import GIReduce.LogSquared.Coordinates.CopyAction
public import GIReduce.LogSquared.Coordinates.BlockRead

@[expose] public section

/-!
# Whole-slot transport through the original orbit representative
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
variable [DecidableEq P] [Nontrivial N.V] (O : SlotOrbit C.activePerm)

abbrev readings (j : O.Rep) := (C.movingAut (O.embed j)).rangeRestrict
abbrev models (j : O.Rep) := SlotFrame.measuredFourth C (O.embed j)

theorem models_stationary : SlotOrbit.Stationary C.movingSystem.fourth O id
    (readings C O) (models C O) := by
  intro j g
  obtain ⟨u,hu⟩ := SlotFrame.measuredFourth_factor C (O.embed j) g
  refine ⟨u⁻¹,fun v => ?_⟩
  change _ = _ • (SlotFrame.measuredFourth C (O.embed j)).act (readings C O j g) (v (O.embed j))
  unfold readings
  rw [hu,← mul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]
  exact (C.movingSystem.atSlot_fourth _ g v).symm

abbrev copyModel := CopyAction.atCopy C.movingSystem.fourth O (models C O) i

theorem copy_factor (g : C.slotFix i) :
    ∃ u : N.powerBase.Kˣ, ∀ v, (copyModel C i O).act
        (readings C O _ (O.transitions.step _ g.val i rfl)) v =
      (u : N.powerBase.K) • fourth N.powerBase.K ((C.fixedAction i).act g) v := by
  exact CopyAction.atCopy_inverse C.movingSystem.fourth O (readings C O)
    (models C O) (models_stationary C O) i g _ (C.movingSystem.atSlot_fourth i g)

end Native
end

end GI.LogSquared.Coordinates
