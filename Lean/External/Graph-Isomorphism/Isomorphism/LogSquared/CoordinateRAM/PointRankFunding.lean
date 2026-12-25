module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankFixed
public import Isomorphism.LogSquared.FrameRAM.NumberedSolver

@[expose] public section

/-! # Read the whole first-panel reserve from the supplied unary allowances -/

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

open GI.LogSquared.Positions

theorem familyBound (t : Query) :
    t.family.widthSum ≤ LinearLayout.mass t.a.A t.a.w :=
  heavy_widthSum t.a.D t.layout

theorem rootPay (t : Query) {m : ℕ} (big : 2^(LinearLayout.mass t.a.A t.a.w) ≤ m) :
    t.node.v.budget 0 ≤ (2^t.node.z.M)^(FrameTree.Plan.factor Test.familyCap) *
      (t.node.v.d^2 * m^66) := by
  have tuned : t.node.v.Tuned := t.family.tuned t.call (large_positive t.radius_le)
  refine (t.node.v.scale tuned 0).trans (Nat.mul_le_mul ?_ ?_)
  · rw [← pow_mul,Nat.mul_comm t.node.z.M]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ tuned.2)
  apply (t.family.initial_weight t.call
    (row_solvable t.a.D t.layout t.model t.b t.left t.right)).trans
  rw [Nat.mul_comm 66,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    ((Nat.pow_le_pow_right (by decide : 0 < 2) t.familyBound).trans big) _)

theorem funding (h : Displayed Γ q) (hr : ∀ i, limit < (q i).r) :
    Node.Funded Γ (fun i => (q i).node) := by
  obtain ⟨m,hm,em⟩ := h.board.budget.names
  exact ⟨_,(Cap.fixed_power (readCap h hr) (FrameTree.Plan.factor Test.familyCap)).mul
    ((Cap.fixed_power (nodeData h).dimension 2).mul (Cap.fixed_power hm 66)),
    fun i => (q i).rootPay (em i)⟩

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
