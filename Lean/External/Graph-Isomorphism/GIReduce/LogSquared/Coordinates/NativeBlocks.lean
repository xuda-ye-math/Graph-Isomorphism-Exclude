module

public import GIReduce.LogSquared.Coordinates.NativeRetained
public import GIReduce.LogSquared.Coordinates.BlockImage

@[expose] public section

/-!
# The restricted motion on the actual nonletter positions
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


abbrev positions := (original C c main a).Blocks c main (orbits C)
abbrev positionsAt := (original C c main a).blockPerm c main (orbits C)
abbrev inside := (original C c main a).here c main (orbits C)
abbrev narrow := (motion C c main a).comap ((original C c main a).here c main (orbits C)).subtype
abbrev sourceSlot := (original C c main a).underlying c main (orbits C)

def place (x : positions C c main a) : C.activeSlots ⊕ C.otherSlots :=
  Sum.inl (sourceSlot C c main a x)

theorem place_injective : Function.Injective (place C c main a) :=
  Sum.inl_injective.comp (sourceSlot C c main a).injective

theorem place_step (g : inside C c main a) (x : positions C c main a) :
    (narrow C c main a).π g (place C c main a x) =
      place C c main a (positionsAt C c main a g x) :=
  congrArg Sum.inl ((original C c main a).underlying_perm c main (orbits C) g x).symm

theorem unchanged (x : positions C c main a) :
    (refined C c main).rows (sourceSlot C c main a x) = none := by
  cases x with
  | inl i => exact (refined C c main).keep _ i.property
  | inr i => exact i.property.2

abbrev atPosition (x : positions C c main a) :=
  ((original C c main a).onBlock c main (orbits C) x).reframe
    (identify C _ c main a (unchanged C c main a x))

end Native
end

end GI.LogSquared.Coordinates

