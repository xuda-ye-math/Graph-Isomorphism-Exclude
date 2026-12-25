module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankFirstPage
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutSupply
public import Isomorphism.LogSquared.FrameRAM.ColumnMatrix
public import GIReduce.LogSquared.Positions.TreeDualTracePolynomial

@[expose] public section

/-! # The initial frame obeys the column and level invariants -/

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
open Node.Local PrefixRead Node.Cascade
open ListedPair.Strata ListedPair.Strata.Layout

variable (t : Query)

theorem firstThin : t.node.Thin := by
  let _ : Module.Finite t.F t.V := Module.Finite.of_basis t.b
  exact Node.Column.matrix (F := t.F) (V := t.V) t.k

theorem countLevels :
    t.rate.u ≤ 2^t.rate.k * (2*t.rate.W) := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) t.radius
  rw [← Nat.mul_assoc,← pow_succ]
  exact Nat.mul_le_mul_right _ (h.trans (Nat.pow_le_pow_right (by decide)
    (show Nat.clog 2 t.radius ≤ Nat.clog 2 t.radius - 1 + 1 from by omega)))

abbrev scope (B E : ℕ) : Scope := ⟨t.radius,t.family.widthSum,B,E⟩

theorem initialSound {B E : ℕ} (hb : baseline t.a.p t.radius t.family.widthSum ≤ B)
    (he : DualAxis.room t.radius t.family.widthSum (depth t.radius) *
      max B t.firstPage.root.N ≤ E) : (t.scope B E).Sound t.firstPage := by
  refine ⟨rfl,rfl,t.radius_le,t.firstThreshold.ge,hb,le_rfl,t.countLevels,?_,t.firstThin,he⟩
  exact t.family.order_bound.trans (t.family.score_bound.trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 65)))

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
