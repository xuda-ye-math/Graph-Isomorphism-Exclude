module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankLocal

@[expose] public section

/-! # Local representation data from the original arithmetic and permutation tables -/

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

variable (h : Displayed Γ q) (j : ∀ i, Fin (q i).sitesAt.length)
    (hj : Num Γ (fun i => (j i).val))

abbrev siteAt (t : Query) (l : Fin t.sitesAt.length) : Heavy t.a.A t.a.w t.a.u :=
  t.sitesAt.get l

include h hj in
set_option maxHeartbeats 500000 in
theorem localRead : Node.Local.Read Γ (fun i => (q i).chart ((q i).siteAt (j i))) := by
  let k := fun i => (q i).siteAt (j i)
  let a := fun i => (q i).a
  have b : Num Γ (fun i => ((a i).numberAt (k i).val).val) :=
    h.board.names.heavyList.get j hj
  have count := h.board.tests.chartOrder k b
  let z : ∀ i, Fin ((a i).localChart (k i)).elements.rows.length :=
    fun i => ⟨0,List.length_pos_of_mem (((a i).localChart (k i)).elements.all 1)⟩
  let g := fun i => ((a i).localChart (k i)).elements.rows.get (z i)
  have zero : Num Γ (fun i => Roster.rank ((a i).localChart (k i)).elements (g i)) :=
    (Num.const Γ 0).congr fun i => (Roster.rank_at _ (z i)).symm
  refine ⟨count,chartCount h j hj,?_,?_,?_,?_⟩
  · intro β Δ e inc x y z hx hy hz
    exact (h.board.tests.pull inc).chartProduct (fun i => k (e i)) (b.weaken inc) x y z hx hy hz
  · intro β Δ e inc x y z hx hy hz
    exact h.charts.matrix inc (fun i => k (e i)) (b.weaken inc) (fun i => g (e i)) (zero.weaken inc) x hx y hy z hz .add
  · intro β Δ e inc x y hx hy
    exact h.charts.matrix inc (fun i => k (e i)) (b.weaken inc) (fun i => g (e i)) (zero.weaken inc) x hx y hy y hy .span
  intro β Δ e inc t ht x y hx hy
  exact (h.charts.matrix inc (fun i => k (e i)) (b.weaken inc) t ht x hx y hy y hy .act).congr
    fun i => congrArg bit (propext ((q (e i)).chartImage (k (e i)) (t i) (x i) (y i)).symm)

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
