module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankEquipped
public import Isomorphism.LogSquared.FrameRAM.ProfileTurn
public import Isomorphism.LogSquared.FrameRAM.SweepEnds

@[expose] public section

/-! # The displayed first frame has the original width and score bounds -/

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

abbrev radius (q : Query) := max q.r highThreshold

def firstRecord (t : Query) :
    Node.Profile.Record t.node.profile t.radius t.family.widthSum (t.radius*t.family.widthSum) where
  Z := Unit
  O := Empty
  B := emptyFamily t.a.p t.radius
  atlas := t.family.atlas
  action := t.family.base t.call (row_solvable t.a.D t.layout t.model t.b t.left t.right)
  width := (t.family.initial t.call (row_solvable t.a.D t.layout t.model t.b t.left t.right)).sum
  score := t.family.score_bound

theorem radius_le (t : Query) : highThreshold ≤ t.radius := le_max_right _ _

theorem firstThreshold (t : Query) : t.node.z.t = DualAxis.threshold := rfl

theorem firstLeaf (q : α → Query) : Node.LeafSolver Γ (fun i => (q i).node) :=
  Node.solvableLeaf (fun i => row_solvable (q i).a.D (q i).layout (q i).model (q i).b
    (q i).left (q i).right)

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
