module

public import GIReduce.LogSquared.Coordinates.NativeStationary
public import GIReduce.LogSquared.Coordinates.NativePinned
public import GIReduce.LogSquared.Coordinates.WholeShift

@[expose] public section

/-!
# The joint tensor action on the mixed ambient group of a restricted label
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

abbrev tensorAt :=
  let _ : ∀ i : C.activeSlots ⊕ C.otherSlots, AddCommGroup ((finalScheme C c main).Slot a i) :=
    (show ∀ i, AddCommGroup ((finalScheme C c main).Slot a i) from inferInstance)
  let _ : ∀ i : C.activeSlots ⊕ C.otherSlots, Module N.powerBase.K ((finalScheme C c main).Slot a i) :=
    (show ∀ i, Module N.powerBase.K ((finalScheme C c main).Slot a i) from inferInstance)
  SlotOrbit.tensor (I := C.activeSlots ⊕ C.otherSlots)
    (narrow C c main a) D (place C c main a) (place_step C c main a)
    (movable C c main a) (number C c main a) (number_place C c main a)
    (original C c main a).labels (OrbitTable.groups D ((original C c main a).Local c main (orbits C)))
    (chartAction C c main a D) (pinned C c main a)

abbrev imageAt := (original C c main a).actual c main (orbits C) D

set_option maxHeartbeats 650000 in
theorem compare_pinned (g : inside C c main a)
    (x : C.activeSlots ⊕ C.otherSlots) (hx : ¬movable C c main a x)
    (hl : ¬lineIndex C c main x) :
    ∃ u : N.powerBase.Kˣ, ∀ v, (narrow C c main a).move g v x =
      (u : N.powerBase.K) • (pinned C c main a x hx).act (Atoms.readProduct
        (original C c main a).labels ((original C c main a).mixedTable c main (orbits C) D) ((original C c main a).actual c main (orbits C) D g)) (v x) := by
  rw [(original C c main a).atoms_actual c main (orbits C) D g]
  exact pin_agrees C c main a g x hx hl

end Native
end

end GI.LogSquared.Coordinates

