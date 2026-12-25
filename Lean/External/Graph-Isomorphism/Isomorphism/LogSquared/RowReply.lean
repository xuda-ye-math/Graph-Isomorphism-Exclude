module

public import Isomorphism.LogSquared.ScalarReply
public import GIReduce.LogSquared.Coordinates.NativeRealized
public import GIReduce.LogSquared.Coordinates.LightPath

@[expose] public section

/-!
# Install the same-prime solver on the original refined coordinate requests
-/

set_option autoImplicit false
namespace GI.LogSquared.Coordinates
open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart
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

variable (T : Extension C c main a hs) (D : atlasAt C c main a hs)

abbrev tracePower := scalarPower (132+widthPower+4)

private theorem wide_scalar (m W r : ℕ) :
    W+r^2+(Cutoff.slots m+2) ≤ 259*(W+(Cutoff.slots m+r^2)) := by
  have : 64 ≤ Cutoff.slots m := le_max_left _ _
  omega

set_option maxHeartbeats 750000 in
theorem stack_width :
    LinearLayout.mass (tableAt C c main a hs)
      ((original C c main a).costs c main (orbits C) _ hs) +
        Cutoff.width d N.action.weight ^ 2 + (Cutoff.slots N.action.weight + 2) ≤
      259 * (original C c main a).scalarCharge c main (orbits C) := by
  unfold tableAt Row.tableAt Row.costs
  rw [Row.mass_eq]
  exact wide_scalar _ _ _

variable (f : PolarFacts) (hd : N.dimension ≤ n)

set_option maxHeartbeats 900000 in
def traceReplies : Replies C c main a hs T D
    (ticket C c main a (n := n) scalarCoefficient tracePower) := by
  let _ := C.fieldEquality
  intro v z
  let R := original C c main a
  exact traceReply D (R.linear c main (orbits C) (R.scanBlocks c main (orbits C) _ hs))
    T.model T.basis main c f (R.joint c main (orbits C) _ hs) v z C.scalarBasis
    ((field_bound C).trans hd) (dimension_bound C c main a T.basis)
    (stack_width C c main a hs)

end Native
end
end GI.LogSquared.Coordinates
