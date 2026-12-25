module

public import Isomorphism.LogSquared.FrameRAM.PassiveAmount

@[expose] public section

/-! # At small width and final score the existing cutoff supplies both enumeration bounds -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open Profile.Layout DualAxis
variable {r W u : α → ℕ}

variable {a : α → Node}

theorem Equipped.allowance (h : Equipped Γ a) (k : ℕ) :
    Num Γ (fun i => 2^(k*(a i).z.M)) := by
  obtain ⟨_,_,_,_,_,entry,_⟩ := h
  exact (Cap.fixed_power entry.cap k).congr fun _ => by rw [← pow_mul, Nat.mul_comm]

theorem Equipped.smallService (h : Equipped Γ a)
    (hr : ∀ i, 0 < r i) (hw : ∀ i, W i ≤ r i * Passive.eighth (r i))
    (hs : ∀ i, (r i)^2 ≤ (a i).z.M) : SmallService Γ r W u :=
  SmallService.narrow (h.allowance (smallRate*256))
    (fun i => Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (hs i))) hr hw

theorem Equipped.endgame (h : Equipped Γ a)
    (hr : ∀ i, 0 < r i) (hw : ∀ i, W i ≤ r i * Passive.eighth (r i))
    (hs : ∀ i, (r i)^2 ≤ (a i).z.M)
    (family : ∀ i, InLevel (r i) (W i) (u i) (a i).profile)
    (order : ∀ i, (a i).profile.amount ≤ 65*u i)
    (stop : ∀ i, u i ≤ W i) : Solved Γ a := by
  apply terminal (h.smallService hr hw hs) hr (h.allowance 65) _ family order h
  intro i
  have small : Passive.eighth (r i) ≤ r i :=
    Nat.find_min' (eighth_exists (r i)) (Nat.le_self_pow (by decide) _)
  have w : u i ≤ (r i)^2 := (stop i).trans ((hw i).trans
    ((Nat.mul_le_mul_left _ small).trans (pow_two _).symm.le))
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (w.trans (hs i)))

end Node

open DualAxis
namespace PassiveLayout
variable {p r s W w u d : ℕ} [Fact p.Prime] {Z V : Type} [Fintype Z]
    (l : Level p r w u Z V (levelLimit r w * d)) (hr : highThreshold ≤ r)
    (hs : s ≤ 2^r) (hW : W ≤ s*r) (hw : w ≤ W)
    [DecidableEq l.I] [∀ i, DecidableEq (l.T i)] [∀ o, Fintype (l.B o).G]
    (i : l.round.index)

theorem arrival_budget (degree : ℕ) :
    r^2 ≤ (destination l hr hs hW hw i degree).z.M := by
  change r^2 ≤ (activeLimits l.pieces DualAxis.threshold).M
  refine le_trans ?_ (activeLimits l.pieces DualAxis.threshold).fits
  change r^2 ≤ 2 * (65*(32*r)^2)
  rw [mul_pow]
  omega

end PassiveLayout

end GI.LogSquared.FrameRAM
end
