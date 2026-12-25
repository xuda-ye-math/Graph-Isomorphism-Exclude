module

public import GIReduce.LogSquared.Coordinates.IndexedMinor
public import GIReduce.LogSquared.Coordinates.StationaryEntry

@[expose] public section

/-! # Determine the stationary image using only scalar evaluations -/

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
variable (a : C.activeSlots) (f : refineSlot C a = true) (g : C.slotFix a)
    (i j : Fin (selectedLines C a c main f).val.length)

def minorAt (x y : Fin ((C.activeDegree a)^4)) : Prop :=
  let v := trialVector C a
  let e := (projectiveFour (C.fixedAction a)).act g
  let u := trialForm C c main a f i
  let w := trialForm C c main a f j
  u (v x) * w (e (v y)) = u (v y) * w (e (v x))

theorem action_iff (m n : ℕ) :
    lineAction C c main a f g m n ↔
      ∃ i j : Fin (selectedLines C a c main f).val.length,
        i.val = m ∧ j.val = n ∧ ∀ x y, minorAt C c main a f g i j x y := by
  let _ := C.fieldEquality
  exact indexedMinor (selectedTable C c main a f) ((projectiveFour (C.fixedAction a)).act g)
    (selectedLength C c main a f) (trialForm C c main a f) (trialVector C a)
    (trialForm_eq C c main a f) (fun x => List.get_mem (SlotFrame.tensorRows C a) (x.cast (SlotFrame.length C a).symm))
    (vectorCover C c main a f) m n

end Physical

end GI.LogSquared.Coordinates.Native
end
