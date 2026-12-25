module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutScope
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutStorage

@[expose] public section

/-! # All funded children fit the original fixed space bound -/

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

theorem child {w m : ℕ} (hk : 0 < x.rate.k) (le : w ≤ x.rate.W)
    (j : Cyclic (ZMod q.p) q.G m Unit) (v : Bases (q.entry j))
    (a : q.Sized j v (max (s.box x) m)) (hm : m ≤ 2 * levelLimit x.rate.r w * s.box x)
    (thin : (q.stack j v).panel.Thin) :
    s.admits first (q.pack j v a (x.rate.k - 1)).page := by
  have base : q.base ≤ s.B := by rw [Board.base,hp,hr,hw]; exact h.base
  have cap : q.u ≤ q.r*q.W := by rw [hu,hr,hw]; exact (Nat.div_le_self _ _).trans h.cap
  have rr := room_next x.rate hk (q.pos.trans_eq hr) le hm
  have st := rr.trans h.room
  have bd := (Nat.le_mul_of_pos_left _ (DualAxis.room_pos _ _ _)).trans st
  have bb : q.base ≤ s.E := base.trans ((le_max_left _ x.root.N).trans h.size)
  refine Or.inr ⟨_,rfl,q.within j v a _ bd bb cap,
    hr.trans h.sameR,hw.trans h.sameW,h.large.trans_eq hr.symm,le_rfl,base,cap,?_,?_,thin,?_⟩
  · change q.u ≤ 2^(x.rate.k - 1) * (2*q.W)
    rw [hu,hw]
    exact score_next x.rate hk h.score
  · exact (full_amount_le q.d.b).trans (Nat.mul_le_mul_left _ q.score)
  · change DualAxis.room q.r q.W (x.rate.k-1) * max s.B (max (s.box x) m) ≤ _
    rw [hr,hw,max_eq_right ((le_max_left _ x.root.N).trans (le_max_left _ m))]
    exact st

end Scope
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
