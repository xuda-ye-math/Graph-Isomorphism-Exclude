module

public import Isomorphism.LogSquared.CoordinateRAM.PointRankOrder

@[expose] public section

/-! # Expose a readable budget for scans and for the measured frame trace -/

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
open GI.LogSquared.Positions.Mixed.Passive GI.LogSquared.Positions.Mixed.Passive.DualAxis

abbrev budget (t : Query) := rowAllowance t.r (LinearLayout.mass t.a.A t.a.w) t.n t.e

theorem trace_bound (t : Query) : t.cost ≤ t.budget := by
  have h := compareRows_bound t.a.D t.layout t.model t.b t.left t.right t.main t.covers t.polar t.le
  rw [finrank_eq_card_basis t.c,Fintype.card_fin] at h
  exact h

theorem reserve (h : Displayed Γ q) :
    ∃ m, Num Γ m ∧ ∀ i, (q i).budget ≤ m i := by
  obtain ⟨a,ha,ea⟩ := h.board.budget.names
  obtain ⟨b,hb,eb⟩ := h.allowance
  refine ⟨_,Setup.limitRead ha hb h.n h.field.size,fun i => ?_⟩
  unfold budget rowAllowance Setup.limitCost
  rw [Nat.mul_comm (comparisonRate threshold highThreshold),pow_mul,pow_add,pow_one,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right 2 (Nat.mul_le_mul (ea i) (eb i))) _)

def Large (t : Query) := t.budget < Nat.card (HeavyProduct t.a.D)

def MainCase : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} (t : β → Query), Displayed Δ t →
    (∀ i, 0 < (t i).k) → (∀ i, (t i).Large) → Computed Δ t

end Query
end ProductRead
end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
