module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutPermits
public import Isomorphism.LogSquared.FrameRAM.CascadeDualWideStop

@[expose] public section

/-! # Transport the page permissions to reindexed requests without extra input -/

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
variable {α : Type} {Γ : Formula.Context α}

structure Supply (c : Control) (N : ℕ) : Prop where
  large : highThreshold ≤ c.x.r
  cutoff : threshold ≤ c.root.a.z.t
  cap : c.x.u ≤ c.x.r*c.x.W
  thin : c.root.a.Thin
  size : c.root.N ≤ N
  authorize : 130*c.x.W < c.root.a.v.active →
    ∀ (q : Board), q.r = c.x.r → q.W = c.x.W → q.p = c.root.a.p → q.u = c.x.u/2 →
    ∀ w, currentWidth q.d.b q.s.B ≤ w → w ≤ c.x.W →
      Board.Warrant q c w N (2 * levelLimit c.x.r w * N)

theorem supply {s : Scope} {x first : Page} (h : s.Sound x) (a : s.admits first x) :
    Supply (x.control (F := s.admits first) a) (s.box x) := by
  refine ⟨h.large,h.cutoff,h.cap,h.thin,le_max_right _ _,?_⟩
  intro big q hr hw hp hu w width le
  exact permits h q hr hw hp hu a (k_pos x.rate h.score h.active big) width le

theorem box_num {s : α → Scope} {x : α → Page}
    (hb : Num Γ (fun i => (s i).B)) (hn : Num Γ (fun i => (x i).root.N)) :
    Num Γ (fun i => (s i).box (x i)) :=
  (hb.iteLe hn hn hb).congr fun _ => Nat.max_def.symm
end Scope
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
