module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankFromDescent
public import Isomorphism.LogSquared.FrameRAM.LocalCrossDescent
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryCheck

@[expose] public section

/-! # Reduce the heavy-coordinate requests to positive equal-rank subspaces -/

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

open GI.LogSquared.Positions GI.LogSquared.FrameRAM.Node.Cascade.Dual
open Node.Local PrefixRead Node.Cascade
open ListedPair.Strata ListedPair.Strata.Layout
open GI.Service
theorem renderOrdinary (main : CFSG) (cv : CoverFacts) (pol : PolarFacts)
    (k : ListedPair.Strata.Layout.Ordinary.Positive) : JobTape.ReadsObserved :=
  renderDescent main cv pol (Node.Local.Cross.descend main cv pol
    (Comparison.kernel (ListedPair.Strata.Layout.Ordinary.service k)))

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
