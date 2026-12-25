module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankRight
public import Isomorphism.LogSquared.FrameRAM.Data

@[expose] public section

/-! # Supply the first frame node in the original faithful action -/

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

abbrev family (t : Query) := (heavyFamily t.a.D t.layout).raise

def node (t : Query) : Node where
  p := t.a.p
  Y := Unit
  z := t.family.limits
  v := t.family.input t.call
  B := {
    e := t.e
    m := t.k*t.k
    n := t.k*t.n
    field := t.c
    coeff := t.matrices
    space := t.spaceBasis }
  degree := t.a.points.length
  act := action t.a
  faithful := faithful t.a

theorem fromNode (hs : Node.Solved Γ (fun i => (q i).node)) : Computed Γ q := hs

theorem nodeData (h : Displayed Γ q) : Node.Data Γ (fun i => (q i).node) := by
  refine ⟨h.field,h.rank.mul h.n,h.rank.mul h.rank,h.board.names.total,
    seed h.board.names h.board.tests,h.pack _ h.left,h.pack _ h.right,?_,?_⟩
  · intro β Δ e inc g x hg hx
    exact (h.pull inc).transform x hx g hg
  intro β Δ e inc j x hj hx
  exact (h.pull inc).rightAct x hx j hj

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
