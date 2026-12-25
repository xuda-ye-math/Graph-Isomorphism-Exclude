module

public import GIReduce.LogSquared.Coordinates.NativeAt
public import GIReduce.LogSquared.Coordinates.RowChoice

@[expose] public section

/-! # Assemble the atlas from the fixed block scan of the original row -/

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

variable [Fintype (Whole C c main (orbits C))] {n : ℕ}
    (hs : listGroup (generatorsAt C c main a n) = cut C c main a)

def readAtlas : atlasAt C c main a hs :=
  (original C c main a).chosenAtlas c main (orbits C) (generatorsAt C c main a n) hs

end Native
end

end GI.LogSquared.Coordinates
