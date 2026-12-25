module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankEnds
public import Isomorphism.LogSquared.FrameRAM.SweepInduction

@[expose] public section

/-! # The first frame for any common rank bound -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack

open GI.RAM.ShortRead GI.Position.Equalizer
namespace ProductRead
variable {x : α → PointBoard}

namespace Query
attribute [local instance] base extension
variable {q : α → Query}

open GI.FiniteAlgebra.Transport GI.LogSquared.Positions.Mixed.Passive
open GI.LogSquared.Positions.Mixed.Passive.DualAxis GI.LogSquared.FrameRAM
attribute [local instance] rowBase rowTower

attribute [local instance] Node.restrict GI.LogSquared.FrameRAM.Node.tower Node.coeffAlg Node.coeffTower Node.oppTower

/-- Fixed-depth verification of the first frame. The bound is common to the
whole context, so this is not yet an input-dependent cost theorem. -/
theorem fixedDepth (main : CFSG) (h : Displayed Γ q) (hlarge : ∀ i, limit < (q i).r)
    (gap : Boundary Γ q) (n : ℕ) (hn : ∀ i, (q i).node.v.P.rank ≤ n) :
    Computed Γ q := by
  have inc : Inclusion Γ Γ id := ⟨id,fun _ _ => rfl⟩
  exact fromNode (Node.atRank main DualAxis.threshold (boundaryEnds gap) n inc
    (fun i => (q i).node) (fun i => (q i).rootWithin) (equipped h (entry h hlarge))
    (fun i => (q i).firstThreshold) hn)

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
