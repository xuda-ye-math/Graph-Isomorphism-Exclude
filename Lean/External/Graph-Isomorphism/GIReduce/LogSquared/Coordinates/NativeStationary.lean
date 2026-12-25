module

public import GIReduce.LogSquared.Coordinates.NativeBlocks
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Checks

@[expose] public section

/-!
# Stationary readings in the common wreath base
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

abbrev chartRead := OrbitTable.read D ((original C c main a).Local c main (orbits C)) ((original C c main a).localRead c main (orbits C))

abbrev chartAction :=
  LocalProduct.action (fun j : D.Rep => (original C c main a).Local c main (orbits C) (D.embed j))
    (fun j => atPosition C c main a (D.embed j))

set_option maxHeartbeats 650000 in
theorem stationary_blocks :
    SlotOrbit.Stationary (narrow C c main a) D (place C c main a)
      (fun j => (original C c main a).localRead c main (orbits C) (D.embed j))
      (fun j => atPosition C c main a (D.embed j)) :=
  fun j g => kept_move C (sourceSlot C c main a (D.embed j)) c main a
    ((original C c main a).onBlock c main (orbits C) (D.embed j)) (unchanged C c main a _)
    ((original C c main a).fixBlock c main (orbits C) (D.embed j) g) _ ((original C c main a).block_factor c main (orbits C) _ g)

theorem stationary_chart :
    SlotOrbit.Stationary (narrow C c main a) D (place C c main a)
      (chartRead C c main a D) (chartAction C c main a D) :=
  (stationary_blocks C c main a D).product

end Native
end

end GI.LogSquared.Coordinates

