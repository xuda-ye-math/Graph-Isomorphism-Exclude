module

public import GIReduce.LogSquared.Coordinates.NativeScan
public import GIReduce.LogSquared.Coordinates.BlockAction
public import GIReduce.LogSquared.Coordinates.RetainAction

@[expose] public section

/-!
# The motion and retained spaces at an actual refined label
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


abbrev initial :=
  Join.scheme (simpleSlots C) C.indexedLines
    (Join.realization (π := C.activePerm) (C.refined N.powerBase.K))

abbrev changes :=
  let _ := C.fieldEquality
  ((refined C c main).slots
    (Join.realization (π := C.activePerm) (C.refined N.powerBase.K))).refinement

abbrev finalScheme :=
  let _ := C.fieldEquality
  (changes C c main).scheme (initial C) (SlotData.positive (positive C))

abbrev slotsAt (x : C.activeSlots ⊕ C.otherSlots) := (finalScheme C c main).Slot a x
abbrev motion := (finalScheme C c main).fixed a

abbrev identify (hi : (refined C c main).rows i = none) :
    slotsAt C c main a (.inl i) ≃ₗ[N.powerBase.K] (original C c main a).spaceAt i :=
  let _ := C.fieldEquality
  (changes C c main).keep (initial C) (SlotData.positive (positive C)) a (.inl i) hi

end Native
end

end GI.LogSquared.Coordinates

