module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankFunding
public import Isomorphism.LogSquared.CoordinateRAM.PointRankInstall

@[expose] public section

/-! # The general comparison reduces to a single uniform strict boundary -/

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

theorem uniformFrames (main : CFSG) (h : Displayed Γ q) (hr : ∀ i, limit < (q i).r)
    (gap : Boundary Γ q) : Node.Solved Γ (fun i => (q i).node) :=
  Node.Cascade.uniform main (boundaryEnds gap) (fun i => (q i).node)
    (fun i => (q i).rootWithin) (equipped h (entry h hr))
    (Or.inl ⟨DualAxis.threshold,fun i => (q i).firstThreshold⟩) (funding h hr)

def GeneralBoundary : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} (z : β → Query), Displayed Δ z →
    (∀ i, InteriorCase limit (z i)) → Boundary Δ z

theorem fromBoundary (main : CFSG) (u : GeneralBoundary) : FrameSolver := by
  intro β Δ z h live _ _ _
  exact uniformFrames main h (fun i => (live i).radius) (u z h live)

theorem render (main : CFSG) (u : GeneralBoundary) : JobTape.ReadsObserved :=
  JobTape.fromInterior (fromBoundary main u)

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
