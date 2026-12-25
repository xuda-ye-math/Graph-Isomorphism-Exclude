module

public import Isomorphism.LogSquared.RowReply

@[expose] public section

/-!
# Ordinary and numerical-source tables with all scalar replies supplied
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

variable [Fintype (Whole C c main (orbits C))] (f : PolarFacts)

variable {H X : Type} [Group H] [Finite X] (S : Origin H N.action)
    (π : H →* Equiv.Perm X) (hπ : Function.Injective π)
    {n : ℕ} (hn : Nat.card X ≤ n) (hd : N.dimension ≤ n)

def suppliedRequests : Requests C c main S π hπ hn scalarCoefficient tracePower :=
  fun j => traceReplies C c main j _ (supplied C c main S π hπ hn j)
    (chartsAt C c main S π hπ hn j) f hd

set_option maxHeartbeats 900000 in
theorem scalar_table (x : N.VectorPair) :
    let A := joined C c main
    let L := entries C c main S π hπ hn hd scalarCoefficient tracePower traceCoefficient_pos
      (supplied C c main S π hπ hn) (suppliedRequests C c main f S π hπ hn hd)
    MatchTable.entryWork A x L ≤ correctedBudget d N.action.weight n scalarCoefficient tracePower ∧
    ∀ z, (MatchTable.input A x L).Good (Fintype.card P) z →
      x.Good (Frame.Coordinate.finish C.simple x z) :=
  realized_leaf C c main S π hπ hn hd scalarCoefficient tracePower traceCoefficient_pos
    (suppliedRequests C c main f S π hπ hn hd) x

namespace PreSource
variable (hs : slotProduct C ^ LocalBudget.exponent ≤ n ^ sourcePower)

def suppliedRequests : Requests C c main hs scalarCoefficient tracePower :=
  fun j => traceReplies C c main j _ (supplied C c main hs j) (chartsAt C c main hs j) f hd

set_option maxHeartbeats 900000 in
theorem scalar_table (x : N.VectorPair) :
    let A := joined C c main
    let L := entries C c main hs hd scalarCoefficient tracePower traceCoefficient_pos
      (suppliedRequests C c main f hd hs)
    MatchTable.entryWork A x L ≤ correctedBudget d N.action.weight n scalarCoefficient tracePower ∧
    ∀ z, (MatchTable.input A x L).Good (Fintype.card P) z →
      x.Good (Frame.Coordinate.finish C.simple x z) :=
  leaf C c main hs hd scalarCoefficient tracePower traceCoefficient_pos
    (suppliedRequests C c main f hd hs) x

end PreSource
end Native
end
end GI.LogSquared.Coordinates
