module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutInventory

@[expose] public section

/-! # Cardinalities of the three local tables -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
open Cascade Cascade.Dual GI.LogSquared.Positions DualAxis FrameTree FrameTree.Levels
open GI.Service
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH
namespace Layout

open Module

theorem length_card {X : Type} (s : CoverTable X) : s.rows.length = Nat.card X := by
  rw [Nat.card_congr (RegularOrder.number s),Nat.card_fin]

theorem clog_bound {X : Type} (s : CoverTable X) {n : ℕ} (h : Nat.clog 2 (Nat.card X) ≤ n) :
    s.rows.length ≤ 2^n := by
  rw [length_card]
  exact (Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide) h)

variable {F V : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V]

omit [Finite F] in
theorem vectors_bound (s : CoverTable V) {n : ℕ} (h : inheritedWidth F V ≤ n) :
    s.rows.length ≤ 2^n := by
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  rw [length_card,Module.natCard_eq_pow_finrank (K := F),inheritedWidth,
    Nat.mul_comm (finrank F V),pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _

omit [Finite F] [Finite V] in
theorem forms_bound (s : CoverTable (Module.Dual F V)) {n : ℕ} (h : inheritedWidth F V ≤ n) :
    s.rows.length ≤ 2^n := by
  let _ : Finite (Module.Dual F V) := Finite.of_injective _ (RegularOrder.number s).injective
  apply vectors_bound (F := F)
  rwa [inheritedWidth,Subspace.dual_finrank_eq]

theorem faithful_bound {G : Type} [Group G] (s : CoverTable G)
    (σ : G →* (V ≃ₗ[F] V)) (hf : Function.Injective σ)
    {n : ℕ} (h : inheritedWidth F V ≤ n) : s.rows.length ≤ 2^(n^2) := by
  have k : finrank F V ≤ inheritedWidth F V :=
    Nat.le_mul_of_pos_right _ (Nat.clog_pos (by decide : 1 < 2)
      (Finite.one_lt_card (α := F)))
  apply clog_bound
  rw [pow_two]
  exact (faithful_charge σ hf).trans (Nat.mul_le_mul (k.trans h) h)
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
