module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankCap

@[expose] public section

/-! # Determine whether complete enumeration of the label group fits the current allowance -/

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

open GI.FiniteAlgebra.Transport
theorem lengthAt (t : Query) (j : t.a.X) :
    (atSite t.a j).length = (t.a.D.chart (t.a.A.color j)).elements.rows.length := by
  unfold atSite coverAt Atlas.atColor
  erw [List.length_map,List.length_map]

theorem orderBound (h : Displayed Γ q) {c : α → ℕ} (hc : Num Γ c) :
    Num Γ (fun i => min (c i) (Nat.card (HeavyProduct (q i).a.D))) := by
  let l := fun i => heavyOrder (q i).a.D
  let n := fun i => (l i).length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  let f := fun i (j : Heavy (q i).a.A (q i).a.w (q i).a.u) =>
    ((q i).a.D.chart ((q i).a.A.color j.val)).elements.rows.length
  have z := atPosition (h.board.tests.pull inc) (fun z => ((l z.1).get z.2).val)
    h.board.names.heavyList.entries
  have hf : Num (Γ.bindFin n) (fun z => f z.1 ((l z.1).get z.2)) :=
    z.count.congr fun z => lengthAt (q z.1) _
  apply (cappedProduct l (fun _ => suborder_full _ _) (fun _ => suborder_distinct _ _)
    f hc h.board.names.heavyList.count hf).congr
  intro i
  exact congrArg (min (c i)) (labelCount_eq (q i).a.D)

theorem affordable (h : Displayed Γ q) {m : α → ℕ} (hm : Num Γ m) :
    Num Γ (fun i => bit (Nat.card (HeavyProduct (q i).a.D) ≤ m i)) := by
  have hz := orderBound h (hm.add (Num.const Γ 1))
  apply (hz.iteLe hm (Num.const Γ 1) (Num.const Γ 0)).congr
  intro i
  split
  · exact (bit_true (by omega)).symm
  · exact (bit_false (by omega)).symm

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
