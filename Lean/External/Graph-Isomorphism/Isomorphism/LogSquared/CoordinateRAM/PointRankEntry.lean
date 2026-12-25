module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankWeights
public import Isomorphism.LogSquared.FrameRAM.Dispatch

@[expose] public section

/-! # Enter the recursive comparison with all site tests and the exact threshold -/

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

abbrev sitesAt (t : Query) : List t.node.v.P.I := heavyOrder t.a.D

theorem entry (h : Displayed Γ q) (hr : ∀ i, limit < (q i).r) :
    Node.Entry Γ (fun i => (q i).node) (fun i => (q i).sitesAt) :=
  ⟨nodeData h,weights h,readLimit h,readCap h hr⟩

def FrameSolver : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} (z : β → Query), Displayed Δ z →
    (∀ i, InteriorCase limit (z i)) →
    Node.Entry Δ (fun i => (z i).node) (fun i => (z i).sitesAt) →
    (∀ i, 0 < (z i).node.v.d) → (∀ i, (z i).node.z.M < (z i).node.v.active) →
    Node.Solved Δ (fun i => (z i).node)

theorem fromFrames (p : FrameSolver) : Solves := by
  apply reducePositive (t := limit)
  intro β Δ z h hc
  apply fromNode
  apply (entry h (fun i => (hc i).radius)).run (fun i => row_solvable (z i).a.D
    (z i).layout (z i).model (z i).b (z i).left (z i).right)
  intro γ Ω e inc hd pos large
  exact p (z ∘ e) (h.pull inc) (fun i => hc (e i)) hd pos large

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
