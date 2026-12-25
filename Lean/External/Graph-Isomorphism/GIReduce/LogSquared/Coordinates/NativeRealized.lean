module

public import GIReduce.LogSquared.Coordinates.NativeExtension
public import GIReduce.LogSquared.Coordinates.NativeEnd

@[expose] public section

/-!
# Leaf matching with the normalized projective action supplied internally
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

variable [Fintype (Whole C c main (orbits C))]
    {H X : Type} [Group H] [Finite X] (S : Origin H N.action)
    (π : H →* Equiv.Perm X) (hπ : Function.Injective π)
    {n : ℕ} (hn : Nat.card X ≤ n) (hd : N.dimension ≤ n)
    (t q : ℕ) (ht : 0 < t)


abbrev supplied (j : (joined C c main).I) :=
  extensionAt C c main j (ready C c main S π hπ hn j)

abbrev Requests := ScalarResponses C c main S π hπ hn t q (supplied C c main S π hπ hn)

variable (B : Requests C c main S π hπ hn t q)

set_option maxHeartbeats 900000 in
include S hπ hn hd ht B in
theorem realized_leaf (x : N.VectorPair) :
    let A := joined C c main
    let L := entries C c main S π hπ hn hd t q ht (supplied C c main S π hπ hn) B
    MatchTable.entryWork A x L ≤ correctedBudget d N.action.weight n t q ∧
    ∀ z, (MatchTable.input A x L).Good (Fintype.card P) z →
      x.Good (Frame.Coordinate.finish C.simple x z) :=
  corrected_leaf C c main S π hπ hn hd t q ht _ B x

end Native
end

end GI.LogSquared.Coordinates

