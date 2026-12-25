module

public import GIReduce.LogSquared.Coordinates.NativeTensor

@[expose] public section

/-!
# The genuine stabilizer and its projected action agree at each nonline position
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

open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
variable [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)

open GI.Vector.Source GI.Position.Batches
variable (a : (joined C c main).I)


variable (D : SlotOrbit (positionsAt C c main a))
variable [Fintype (Whole C c main (orbits C))]

scoped instance slotAdd (i : C.activeSlots ⊕ C.otherSlots) :
    AddCommGroup ((finalScheme C c main).Slot a i) :=
  (show ∀ j, AddCommGroup ((finalScheme C c main).Slot a j) from inferInstance) i

scoped instance slotScalar (i : C.activeSlots ⊕ C.otherSlots) :
    Module N.powerBase.K ((finalScheme C c main).Slot a i) :=
  (show ∀ j, Module N.powerBase.K ((finalScheme C c main).Slot a j) from inferInstance) i

set_option maxHeartbeats 800000 in
theorem matches_image (g : inside C c main a) :
    (tensorAt C c main a D).Matches (lineIndex C c main)
      (imageAt C c main a D g) ((narrow C c main a).π g) ((narrow C c main a).lift g) := by
  exact WholeShift.matches_all (I := C.activeSlots ⊕ C.otherSlots)
    (narrow C c main a) D (place C c main a) (place_step C c main a)
    (movable C c main a) (number C c main a) (number_place C c main a)
    (original C c main a).labels (OrbitTable.groups D ((original C c main a).Local c main (orbits C)))
    (chartRead C c main a D) (chartAction C c main a D) (pinned C c main a)
    ((original C c main a).atom c main (orbits C)) (lineIndex C c main) (stationary_chart C c main a D) g
    (lines_preserved C c main a g) (compare_pinned C c main a D g)

end Native
end

end GI.LogSquared.Coordinates

