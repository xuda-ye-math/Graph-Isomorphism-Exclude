module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutStorage

@[expose] public section

/-! # Billing the physical call against the old local width -/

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
namespace Board
variable (q : Board) {m : ℕ} {X : Type} (j : Cyclic (ZMod q.p) q.G m X)
    (v : Bases (q.entry j))

variable {N : ℕ} (s : q.Sized j v N) (k : ℕ)
    (x : Rate) (h₁ : q.r = x.r) (h₂ : q.W = x.W)
    (h₃ : k+1 = x.k) (h₄ : q.u = x.u / 2)
    (cap : q.u ≤ q.r*q.W) {w : ℕ} (width : currentWidth q.d.b q.s.B ≤ w)

include h₁ h₂ h₃ h₄ cap width in
theorem charge : (q.pack j v s k).page.initial.fee ≤ x.allowance w m := by
  rw [Archive.fee]
  apply x.next (y := q.rate k) (w := w) (q.stack j v).panel h₁ h₂ h₃ h₄ (q.cutoff cap)
    (frame_tuned q.d.b threshold q.count q.s.act q.s.faithful j q.pos)
    ((frame_area q.d.b threshold q.count q.s.act q.s.faithful j).trans
      (Nat.mul_le_mul_left _ (q.square j)))
  exact (frame_weight q.d.b threshold q.count q.s.act q.s.faithful j q.s.B).le.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ width)))

end Board
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
