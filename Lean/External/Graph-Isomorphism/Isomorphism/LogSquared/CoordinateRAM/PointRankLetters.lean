module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankBook

@[expose] public section

/-! # Supply the root alphabet directly from the chart tables -/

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

open PrefixRead BranchPlan.Reached GI.LogSquared.Positions

set_option maxHeartbeats 600000 in
theorem bookRead (h : Displayed Γ q) : Node.Book.Read Γ (fun i => (q i).book) := by
  have hv := h.sizes.total h.board.names
  refine ⟨hv,hv.congr (fun i => (q i).a.forms_size.symm),?_,?_,?_⟩
  · intro β Δ e inc v hw
    have u := h.pull inc
    let x := fun i => (q (e i)).a
    exact (Roster.decode (fun i => Hit.sites (x i)) (fun i => (x i).vecAt)
      (fun i => (x i).vectorList) (fun _ => rfl) u.board.names.heavyList.count u.sizes v hw).1
  · intro β Δ e inc v hw
    have u := h.pull inc
    let x := fun i => (q (e i)).a
    have w : Num (Δ.bindFin fun i => (heavyOrder (x i).D).length)
        (fun z => ((x z.1).formAt ((heavyOrder (x z.1).D).get z.2)).rows.length) :=
      Num.congr u.sizes fun _ => (List.length_map _).symm
    exact (Roster.decode (fun i => Hit.sites (x i)) (fun i => (x i).formAt)
      (fun i => (x i).formList) (fun _ => rfl) u.board.names.heavyList.count w v hw).1
  intro β Δ e inc x g hx hg
  have u := h.pull inc
  have f := MatrixTests.letters (x := fun i => (q (e i)).a) (MatrixActions.fixed (x := fun i => (q (e i)).a) u.charts.matrix) u.board.tests
  apply (f.frame u.board.names u.sizes (fun i => (q (e i)).namedElement (g i)) hg x hx).congr
  intro i
  exact congrArg bit (propext ((q (e i)).rowAt (g i) (x i)))

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
