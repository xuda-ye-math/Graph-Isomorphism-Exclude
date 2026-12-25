module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankInventory
public import Isomorphism.LogSquared.FrameRAM.LocalEmpty

@[expose] public section

/-! # The root inventory is readable from the board -/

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
open Node.Local PrefixRead

theorem loaded (h : Displayed Γ q) :
    Loaded Γ (v := fun i => (q i).node) (r := fun i => (q i).radius)
      (W := fun i => (q i).family.widthSum) (u := fun i => (q i).radius*(q i).family.widthSum)
      (fun i => (q i).sitesAt) (fun i => (q i).world) (fun i => (q i).inventory) := by
  refine ⟨?_,?_,nilRead,?_⟩
  · intro β Δ e inc j hj
    have w : Node.Local.Seen Δ (fun i => ⟨(q (e i)).chart ((q (e i)).siteAt (j i)),
        (q (e i)).forms ((q (e i)).siteAt (j i))⟩) :=
      paired (h.pull inc) j hj
    exact Eq.mp (congrArg (Node.Local.Seen Δ) (funext fun i =>
      ((q (e i)).inventoryFront ((q (e i)).siteAt (j i))).symm)) w
  · intro β Δ e inc j hj g hg
    exact labelRead (h.pull inc) j hj g hg
  · intro β Δ e inc g hg w
    exact Word.const Δ (Codec.nat.list.put [])

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
