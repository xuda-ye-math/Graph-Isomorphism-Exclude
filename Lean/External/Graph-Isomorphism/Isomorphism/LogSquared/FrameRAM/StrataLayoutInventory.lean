module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutBoard

@[expose] public section

/-! # Reusing the same passive ordering after restricting the input group -/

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

def stock : Inventory (q.stack j v).panel.profile q.r q.W q.u where
  recd :=
    { Z := q.s.Z
      base := by
        let _ := q.s.single
        exact Fintype.ofSubsingleton q.s.single.default
      O := q.s.O
      B := q.s.B
      atlas := (q.data j).atlas
      action := (q.data j).passive
      width := (q.data j).sum
      score := (q.data j).score }
  single := q.s.single
  labels := q.d.labels
  vectors := q.d.vectors
  forms := q.d.forms
  sites := q.s.sites
  old := q.s.labels
  points := q.s.vectors
  tests := q.s.forms

theorem locate (g : (q.stack j v).panel.passiveImage) :
    ∃ y : Full q.s.U Unit, g.val = q.s.order.action y ∧
      (q.stock j v).code g = addresses q.s.order y := by
  let e := MulEquiv.ofBijective q.s.act.rangeRestrict
    ⟨fun _ _ h => q.s.faithful (congrArg Subtype.val h),q.s.act.rangeRestrict_surjective⟩
  let w := Subgroup.inclusion (frame_range q.d.b threshold q.count q.s.act q.s.faithful j) g
  exact ⟨q.s.place (e.symm w),congrArg Subtype.val (e.apply_symm_apply w).symm,rfl⟩

abbrev letter : Letters (q.stack j v).panel q.target.sites := ⟨q.d.names,q.d.tests⟩

structure Sized (N : ℕ) : Prop where
  pos : 0 < m
  slots : q.d.sites.rows.length ≤ N
  bounded : Packet.Fits N (q.stack j v).panel

def pack {N : ℕ} (s : q.Sized j v N) (k : ℕ) : Archive where
  shape := q.stack j v
  letters := q.letter j v
  rate := q.rate k
  N := N
  inventory := q.stock j v
  active _ := rfl
  passive := q.locate j v
  price := rfl
  logOrder _ := rfl
  cutoff := rfl
  pos := s.pos
  slots := s.slots
  bounded := s.bounded

end Board
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
