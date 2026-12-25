module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankSites

@[expose] public section

/-! # Compare the charged scan cutoff with the exact active mass -/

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

abbrev limit := max threshold highThreshold

theorem amount (t : Query) : t.node.v.active ≤ initialMass t.a.D := by
  change (∑ j : Heavy t.a.A t.a.w t.a.u, Nat.clog 2 (Nat.card (component t.a.D j))) ≤ _
  apply Finset.sum_le_sum
  intro j _
  let _ := Fintype.ofList (t.a.D.chart (t.a.A.color j.val)).elements.rows
    (t.a.D.chart (t.a.A.color j.val)).elements.all
  rw [activeBits,(t.a.D.chart _).elements.length]
  exact Nat.le_add_left _ _

theorem labels_le (t : Query) : GI.LogSquared.Positions.Mixed.Chart.labelCount t.a.D ≤ 2^t.node.v.active := by
  rw [labelCount_eq,HeavyProduct,Nat.card_pi]
  change _ ≤ 2^(∑ j : Heavy t.a.A t.a.w t.a.u, Nat.clog 2 (Nat.card (component t.a.D j)))
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun _ _ => Nat.le_pow_clog (by decide) _

theorem cutoff (t : Query) (hr : limit < t.r) :
    t.node.z.M ≤ scanBits t.a.A t.a.w t.r limit := by
  change FrameTree.cutoff t.node.v.active (max t.r highThreshold * (threshold+1))
    (max t.r highThreshold ^ 2) ≤ _
  rw [max_eq_left ((le_max_right _ _).trans hr.le)]
  apply le_trans _ (rootCut_le t.a.D t.layout limit)
  unfold rootCut FrameTree.cutoff
  apply max_le_max
  · rw [sq]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
  · exact Nat.succ_le_succ (Nat.sqrt_le_sqrt (Nat.mul_le_mul t.amount
      (Nat.mul_le_mul_left t.r (Nat.add_le_add_right (le_max_left threshold highThreshold) 1))))

theorem beyond {t : Query} (hc : InteriorCase limit t) :
    t.node.z.M < t.node.v.active := by
  have h := hc.labels.trans_le t.labels_le
  exact (t.cutoff hc.radius).trans_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h)

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
