module

public import GIReduce.LogSquared.Coordinates.NativeBasis
public import GIReduce.LogSquared.Coordinates.NativeMatch
public import GIReduce.LogSquared.Coordinates.SchemePackage

@[expose] public section

/-!
# Construct the mixed projective action at the actual scanned label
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

variable [Fintype (Whole C c main (orbits C))] {n : ℕ}
    (hs : listGroup (generatorsAt C c main a n) = cut C c main a)


abbrev scanned := (original C c main a).scanBlocks c main (orbits C)
  (generatorsAt C c main a n) hs

set_option maxHeartbeats 550000 in
def extensionAt : Extension C c main a hs :=
  SlotModel.package (test := lineTest C c main) (finalScheme C c main) a (inside C c main a)
    (tensorAt C c main a (scanned C c main a hs))
    (lineIndex C c main) (lineField C c main a) (lines_out C c main a)
    (mapAt C c main a hs) (matches_image C c main a (scanned C c main a hs))
    (basisAt C c main a)

theorem extension_size :
    (extensionAt C c main a hs).size ≤ N.action.weight ^ (132+widthPower+4) :=
  dimension_bound C c main a (extensionAt C c main a hs).basis

end Native
end

end GI.LogSquared.Coordinates

