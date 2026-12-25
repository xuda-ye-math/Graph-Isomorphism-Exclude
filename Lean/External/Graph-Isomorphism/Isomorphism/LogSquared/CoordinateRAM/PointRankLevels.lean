module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankUniform
public import Isomorphism.LogSquared.FrameRAM.CascadeDualDriver

@[expose] public section

/-! # Funding every change from the original linear layout -/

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

def rate (t : Query) : Rate where
  r := t.radius
  W := t.family.widthSum
  k := Nat.clog 2 t.radius - 1
  u := t.radius * t.family.widthSum
  passive := 0

theorem coverLevels (t : Query) :
    t.rate.price t.node ≤ t.node.v.d^2 * 2^(ledgerRate threshold * (t.family.widthSum+t.radius^2)) := by
  have h := large_positive t.radius_le
  refine (t.rate.bound t.node (reserve_root (t := threshold) h
    (t.family.order_bound.trans t.family.score_bound)) (t.family.tuned t.call h)
    (t.family.area t.call)).trans ?_
  exact (Nat.mul_le_mul_left _ (t.family.initial_weight t.call
    (row_solvable t.a.D t.layout t.model t.b t.left t.right))).trans
      (ledger_price (t := threshold) (gate_two t.radius_le))

theorem fundLevels (h : Displayed Γ q) (hr : ∀ i, limit < (q i).r) :
    ∃ n, Num Γ n ∧ ∀ i, (q i).rate.price (q i).node ≤ n i := by
  obtain ⟨a,ha,ea⟩ := h.board.budget.names
  obtain ⟨b,hb,eb⟩ := h.allowance
  refine ⟨_,(Cap.fixed_power (nodeData h).dimension 2).mul
    (Cap.fixed_power (ha.mul hb) (ledgerRate threshold)),fun i => ((q i).coverLevels).trans ?_⟩
  have eq : (q i).radius ^ 2 = (q i).r ^ 2 :=
    congrArg (· ^ 2) (max_eq_left ((le_max_right _ _).trans (hr i).le))
  rw [eq,Nat.mul_comm (ledgerRate threshold),
    pow_mul,pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (q i).familyBound).trans (ea i)) (eb i)) _)

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
