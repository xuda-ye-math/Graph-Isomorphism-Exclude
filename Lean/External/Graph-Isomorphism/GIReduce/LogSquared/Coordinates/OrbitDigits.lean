module

public import GIReduce.LogSquared.Coordinates.CopyTest

@[expose] public section

/-! # Isolate the two extra row digits in a selected orbit -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.Vector.Affine GI.LogSquared.Models
open GI.Vector.Coordinates.Decompose.Effective
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] [DecidableEq P] (C : N.Chief)


namespace Physical
variable (c : CoverFacts) (main : GI.CFSG)

open GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data
open GI.Vector.Coordinates.SlotOrbit

abbrev lineIndex (r : Row C c main) (i : C.activeSlots) : Fin (extra C c main i).count :=
  (rows C c main).get r (.inr i)

abbrev stepAt (g : N.G) (a : C.activeSlots) : C.slotFix (first C a) :=
  (orbits C).transitions.step _ g a rfl

def lineAction (i : C.activeSlots) (hi : refineSlot C i = true)
    (g : C.slotFix i) (m n : ℕ) : Prop :=
  let A := LineTable.refined (selectedLines C i c main hi).property
    (SlotFrame.complete C i)
  related A A ((projectiveFour (C.fixedAction i)).act g) m n

set_option maxHeartbeats 800000 in
theorem extra_test (r s : Row C c main) (g : N.G) (a : C.activeSlots)
    (ha : ¬compress C a) :
    let _ := C.fieldEquality
    moves C c main r s g a ↔
      select (((refined C c main).arrows g a).follows)
          ((extra C c main (C.activePerm g a)).key (lineIndex C c main r _)) =
        (extra C c main a).key (lineIndex C c main s _) := by
  let _ := C.fieldEquality
  constructor
  · exact fun he => congrArg Prod.snd he
  intro he
  apply Prod.ext
  · let L := row C c main (label C c main r)
    let R := row C c main (label C c main s)
    exact ((simpleSlots C).point_test L.label R.label g a).mpr (fun h => (ha h).elim)
  exact he

end Physical

end GI.LogSquared.Coordinates.Native
end
