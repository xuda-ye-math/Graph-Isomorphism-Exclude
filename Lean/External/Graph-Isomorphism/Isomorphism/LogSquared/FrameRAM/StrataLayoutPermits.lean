module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutChild

@[expose] public section

/-! # Every positive strict comparison is authorized by its own dimension -/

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
namespace Scope
variable {s : Scope} {x first : Page} (h : s.Sound x)
    (q : Board) (hr : q.r = x.rate.r) (hw : q.W = x.rate.W)
    (hp : q.p = x.root.a.p) (hu : q.u = x.rate.u / 2)

include h hr hw hp hu

theorem permits (a : s.admits first x) {w : ℕ} (hk : 0 < x.rate.k)
    (width : currentWidth q.d.b q.s.B ≤ w) (le : w ≤ x.rate.W) :
    Board.Warrant q (x.control (F := s.admits first) a) w (s.box x)
      (2 * levelLimit x.rate.r w * s.box x) := by
  refine ⟨hr,hw,hk,hu,width,?_,?_⟩
  · rw [Board.base,hp,hr,hw]
    exact h.base.trans (le_max_left _ _)
  intro m j v sz hm thin
  exact Archive.initial _ (child h q hr hw hp hu (first := first) hk le j v sz hm thin)

end Scope
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
