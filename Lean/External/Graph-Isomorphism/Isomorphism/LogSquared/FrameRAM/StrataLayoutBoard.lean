module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutRear

@[expose] public section

/-! # The ordered product that receives a strict recursive call -/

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

structure Board where
  p : ℕ
  [prime : Fact p.Prime]
  r : ℕ
  W : ℕ
  u : ℕ
  d : Front p r
  s : Rear p r
  pos : 0 < r
  fits : W ≤ 2^r*r
  total : currentWidth d.b s.B ≤ W
  score : d.score ≤ u

attribute [instance] Board.prime

namespace Board
variable (q : Board)

abbrev G := nextGroup q.d.b q.s.P
abbrev target := q.d.order q.s.order.degree
abbrev degree := q.target.degree
abbrev map := toFrame q.d.b q.s.act
abbrev play := q.target.action.comp q.map

theorem faithful : Function.Injective q.play :=
  q.target.faithful.comp (frame_inj q.d.b q.s.act q.s.faithful)

theorem count : Fintype.card q.d.I + 1 ≤ 2^(32*q.r) :=
  panel_count q.d.b q.pos (le_refl (2^q.r)) q.fits ((Nat.le_add_left _ _).trans q.total)

abbrev entry {m : ℕ} {X : Type} (j : Cyclic (ZMod q.p) q.G m X) :=
  frameEntry q.d.b threshold q.count q.s.act q.s.faithful j

abbrev rate (k : ℕ) : Rate := ⟨q.r,q.W,k,q.u,66*q.s.width⟩

variable {m : ℕ} {X : Type} (j : Cyclic (ZMod q.p) q.G m X)

def stack (v : Bases (q.entry j)) : Stacked where
  p := q.p
  J := q.s.J
  U := q.s.U
  finite _ := Fintype.ofFinite _
  eqU _ := Classical.typeDecidableEq _
  back := q.s.order
  z := activeLimits q.d.b threshold
  job := q.entry j
  bases := v
  front := q.target
  sorted := serial_rank _
  compatible g := ⟨q.s.place (j.incl g).1,rfl⟩

theorem square : (childNamed q.d.b j).squareCost ≤ q.u :=
  (child_square q.d.b j).le.trans q.score

abbrev data := initialData q.d.b threshold q.count q.s.act q.s.faithful j q.s.D q.total (q.square j)

end Board
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
