module

public import Isomorphism.LogSquared.InternalLeaf

@[expose] public section

/-!
# A homogeneous service with no dependence on structural passes

The original source is used in a proof of a numerical inequality.
The scalar procedure uses that inequality, then the packed action
and its cyclic kernel suffice for matching the entire table.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Affine GI.LogSquared.Models
open GI.Vector.Source GI.Position.Batches
open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
variable {p d s k r : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (main : GI.CFSG)

variable [Nontrivial N.V] (c : CoverFacts) (f : PolarFacts)
    [Fintype (Whole C c main (orbits C))]
    (A : Central.Pack N.initial Chief.tablePower r)
    (B : Cyclic.Block) (h : N.Envelope k s) (u : GI.LogSquared.Chief.FromCover N s)
    (x : N.VectorPair)

set_option maxHeartbeats 1200000 in
def internalLeaf :
    {z : N.Raw × ℕ // x.Good z.1 ∧ z.2 ≤
      LogSquaredBudget (expenseA k B.fee scalarCoefficient tracePower) (expenseB k B.fee scalarCoefficient tracePower) s d} := by
  let hs := source_slots C main u
  let hd := Nat.le_add_left N.dimension s
  let L := PreSource.entries C c main hs hd scalarCoefficient tracePower traceCoefficient_pos
    (PreSource.suppliedRequests C c main f hd hs)
  exact packLeaf C main c A B h x L (PreSource.scalar_table C c main f hd hs x).1

def service (main : GI.CFSG) (c : CoverFacts) (f : PolarFacts)
    (B : Cyclic.Block) (d k r : ℕ) :
    Central.Survey.Service d k r (expenseA k B.fee scalarCoefficient tracePower) (expenseB k B.fee scalarCoefficient tracePower) where
  ask F h u C A x :=
    let _ := F.dimension_pos_iff.mp C.positive
    let _ := Fintype.ofFinite (Whole C c main (orbits C))
    internalLeaf C main c f A B h u x

end GI.LogSquared.Coordinates.Native
