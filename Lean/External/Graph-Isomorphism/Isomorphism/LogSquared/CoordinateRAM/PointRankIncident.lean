module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankLocalRead
public import Isomorphism.LogSquared.FrameRAM.LocalDual

@[expose] public section

/-! # Read the inherited dual table and the zero pairing at every heavy position -/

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

abbrev forms (t : Query) (k : Heavy t.a.A t.a.w t.a.u) :
    (t.chart k).DualList := t.a.formAt k

variable (h : Displayed Γ q) (j : ∀ i, Fin (q i).sitesAt.length)
    (hj : Num Γ (fun i => (j i).val))
include h hj

theorem paired : Node.Local.Paired Γ (a := fun i => (q i).chart ((q i).siteAt (j i)))
    (fun i => (q i).forms ((q i).siteAt (j i))) := by
  let k := fun i => (q i).siteAt (j i)
  have b : Num Γ (fun i => ((q i).a.numberAt (k i).val).val) :=
    h.board.names.heavyList.get j hj
  refine ⟨localRead h j hj,(chartCount h j hj).congr (fun _ => (List.length_map _).symm),?_⟩
  intro β Δ e inc v hv y hy
  apply (h.charts.pair inc (fun i => k (e i)) (b.weaken inc) hv hy).congr
  intro i
  apply congrArg bit
  apply propext
  exact ((q (e i)).a.commonPair (k (e i)) (v i) (y i)).trans
    ((globalHeavy (q (e i)).a.D).same_site _ _ _)

theorem labelRead (g : ∀ i, (q i).node.Universe)
    (hg : Scan.Table Γ (fun i => (q i).world.perm (g i))) :
    Num Γ (fun i => ((q i).chart ((q i).siteAt (j i))).label
      ((g i).1 ((q i).sitesAt.get (j i)))) := by
  let k := fun i => (q i).siteAt (j i)
  have b : Num Γ (fun i => ((q i).a.numberAt (k i).val).val) :=
    h.board.names.heavyList.get j hj
  apply (h.board.tests.baseRankRead (fun i => (q i).namedElement (g i).1) hg k b).congr
  intro i
  exact congrArg (Roster.rank _) ((q i).localAt (g i).1 (k i))

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
