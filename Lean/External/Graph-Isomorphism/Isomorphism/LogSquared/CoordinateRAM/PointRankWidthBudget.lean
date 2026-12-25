module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankLoaded
public import Isomorphism.LogSquared.FrameRAM.LocalDimension
public import Isomorphism.LogSquared.FrameRAM.LocalAllowance

@[expose] public section

/-! # Computing the true width of the retained sites -/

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

open BranchPlan.Reached

theorem chartWidth (h : Displayed Γ q) :
    Num Γ (fun i => (q i).family.widthSum) := by
  let n := fun i => (q i).sitesAt.length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have a := localRead (h.pull inc) Sigma.snd (Num.finIndex Γ n)
  have count : Num Γ n := h.board.names.heavyList.count
  apply (count.sumFin (f := fun i j => ((q i).chart ((q i).siteAt j)).width) a.width).congr
  intro i
  exact Fintype.sum_equiv (Node.RegularOrder.number (Hit.sites (q i).a)).symm
    _ ((q i).family.L.bits) fun _ => rfl

theorem panelReserve (h : Displayed Γ q) (hr : ∀ i, limit < (q i).r) :
    Node.Local.Allowance Γ (fun i => (q i).radius) (fun i => (q i).family.widthSum) := by
  refine ⟨Meter.maximum h.radius (Num.const _ highThreshold),chartWidth h,
    fun i => large_positive (q i).radius_le,?_,fun i =>
      (q i).family.total.trans (Nat.mul_le_mul_right _
        ((Nat.le_add_right _ 1).trans (q i).family.count))⟩
  obtain ⟨a,ha,ea⟩ := h.board.budget.names
  obtain ⟨b,hb,eb⟩ := h.allowance
  refine ⟨_,ha.mul hb,fun i => ?_⟩
  have eq : (q i).radius = (q i).r :=
    max_eq_left ((le_max_right _ _).trans (hr i).le)
  rw [eq,pow_add]
  exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (q i).familyBound).trans (ea i)) (eb i)

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
