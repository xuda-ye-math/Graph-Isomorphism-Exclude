module

public import GIReduce.LogSquared.Coordinates.NativePlaces

@[expose] public section

/-!
# The retained action on every nonmoving tensor position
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


abbrev fixedLetters :=
  (original C c main a).split.pinned (W := (finalScheme C c main).Slot a) (sumIndex C)
    (original C c main a).labels (original C c main a).J (original C c main a).full (atLarge C c main a)

def pinned (x : C.activeSlots ⊕ C.otherSlots) (hx : ¬movable C c main a x) :
    Normalized N.powerBase.K (∀ j, Atoms.Product ((original C c main a).labels j)) (slotsAt C c main a x) :=
  if hl : lineIndex C c main x then Normalized.trivial _ _ _
  else fixedLetters C c main a x (outside C c main a x hx hl)

set_option maxHeartbeats 1200000 in
theorem pin_agrees (g : inside C c main a)
    (x : C.activeSlots ⊕ C.otherSlots) (hx : ¬movable C c main a x)
    (hl : ¬lineIndex C c main x) :
    ∃ u : N.powerBase.Kˣ, ∀ v, (narrow C c main a).move g v x =
      (u : N.powerBase.K) • (pinned C c main a x hx).act
        ((original C c main a).factors ((original C c main a).intoBranch c main (orbits C) g)) (v x) := by
  rw [pinned,dite_eq_right hl]
  have h := SlotSplit.pin_factor (motion C c main a) (original C c main a).split (sumIndex C)
    (original C c main a).labels (original C c main a).J (original C c main a).q (original C c main a).full (atLarge C c main a) (large_agrees C c main a)
    ((original C c main a).intoBranch c main (orbits C) g) x (outside C c main a x hx hl) (prior_out C c main x hl)
  exact h

end Native
end

end GI.LogSquared.Coordinates

