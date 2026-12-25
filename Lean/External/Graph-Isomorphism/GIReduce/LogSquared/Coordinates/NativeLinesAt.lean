module

public import GIReduce.LogSquared.Coordinates.NativeBlocks
public import GIReduce.LogSquared.Coordinates.RetainLine

@[expose] public section

/-!
# The new line positions together with the original abelian lines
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


def lineIndex : C.activeSlots ⊕ C.otherSlots → Prop
  | .inl j => (refined C c main).rows j ≠ none
  | .inr _ => True

instance lineTest : DecidablePred (lineIndex C c main) :=
  Classical.decPred _

def lineField (x : C.activeSlots ⊕ C.otherSlots) (h : lineIndex C c main x) :
    slotsAt C c main a x ≃ₗ[N.powerBase.K] N.powerBase.K := by
  let _ := C.fieldEquality
  cases x with
  | inl i =>
    exact (changes C c main).selectedLine (initial C)
      (SlotData.positive (positive C)) a (.inl i) h
  | inr i =>
    exact (changes C c main).keep (initial C)
      (SlotData.positive (positive C)) a (.inr i) rfl

theorem lines_preserved (g : inside C c main a) (x : C.activeSlots ⊕ C.otherSlots)
    (h : lineIndex C c main x) :
    lineIndex C c main ((narrow C c main a).π g x) := by
  cases x with
  | inr i => exact trivial
  | inl i =>
    have hi := (refined C c main).arrows g.val.val i
    have he := GI.LogSquared.Coordinates.stable (hi.follows)
    change (refined C c main).rows i ≠ none at h
    change (refined C c main).rows (C.movingSystem.π g.val.val i) ≠ none
    intro hz
    rw [hz] at he
    cases hw : (refined C c main).rows i with
    | none => exact h hw
    | some _ => rw [hw] at he; contradiction

end Native
end

end GI.LogSquared.Coordinates

