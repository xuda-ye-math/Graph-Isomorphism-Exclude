module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutSubmit

@[expose] public section

/-! # Admissible child comparisons at a fixed parent budget -/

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

/-- The upper bound on the prime dimension is used for storage only.
Each actual call is charged at its own dimension. -/
structure Warrant (q : Board) (c : Control) (w N U : ℕ) : Prop where
  r : q.r = c.x.r
  W : q.W = c.x.W
  k : 0 < c.x.k
  u : q.u = c.x.u / 2
  width : currentWidth q.d.b q.s.B ≤ w
  base : q.base ≤ N
  permits : ∀ {m : ℕ} (j : Cyclic (ZMod q.p) q.G m Unit)
    (v : Bases (q.entry j)) (s : q.Sized j v (max N m)), m ≤ U →
    (q.stack j v).panel.Thin →
    c.legal (q.pack j v s (c.x.k-1)).page.initial

theorem Warrant.mono {q : Board} {c : Control} {w N U V : ℕ}
    (h : Warrant q c w N U) (k : V ≤ U) : Warrant q c w N V :=
  {h with permits := fun j v s e => h.permits j v s (e.trans k)}

end Board
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
