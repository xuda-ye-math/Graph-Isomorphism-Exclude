module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankCutoff
public import Isomorphism.LogSquared.FrameRAM.Weights

@[expose] public section

/-! # Recover the panel cutoff and a paid terminal budget from the chart -/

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

theorem local_size (t : Query) (j : Heavy t.a.A t.a.w t.a.u) :
    Nat.clog 2 (atSite t.a j.val).length = t.node.v.P.u j := by
  let _ := Fintype.ofList (t.a.D.chart (t.a.A.color j.val)).elements.rows
    (t.a.D.chart (t.a.A.color j.val)).elements.all
  rw [lengthAt,(t.a.D.chart _).elements.length]
  rfl

theorem weights (h : Displayed Γ q) :
    Node.Weights Γ (fun i => (q i).node) (fun i => heavyOrder (q i).a.D) := by
  refine ⟨sites h,fun _ => suborder_distinct _ _,?_⟩
  let l := fun i => heavyOrder (q i).a.D
  let n := fun i => (l i).length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have z := atPosition (h.board.tests.pull inc) (fun z => ((l z.1).get z.2).val)
    h.board.names.heavyList.entries
  exact (Cap.log_num z.count).congr fun z => local_size (q z.1) _

theorem readLimit (h : Displayed Γ q) : Num Γ (fun i => (q i).node.z.M) := by
  have r := Meter.maximum h.radius (Num.const _ highThreshold)
  exact Meter.threshold (weights h).amount (r.mul (Num.const _ (threshold+1)))
    (Cap.fixed_power r 2)

theorem readCap (h : Displayed Γ q) (hr : ∀ i, limit < (q i).r) :
    Num Γ (fun i => 2^(q i).node.z.M) := by
  obtain ⟨_,w,c⟩ := scanReserve h limit
  exact (Cap.capped w (readLimit h)).congr fun i =>
    min_eq_right ((Nat.pow_le_pow_right (by decide) ((q i).cutoff (hr i))).trans (c i))

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
