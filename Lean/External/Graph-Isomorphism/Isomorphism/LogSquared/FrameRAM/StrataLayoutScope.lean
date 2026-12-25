module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutWarrant
public import Isomorphism.LogSquared.FrameRAM.StrataArchiveLoaded
public import Isomorphism.LogSquared.FrameRAM.CascadeDualRadius

@[expose] public section

/-! # A single storage allowance and an invariant for all recursive headers -/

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

structure Scope where
  r : ℕ
  W : ℕ
  B : ℕ
  E : ℕ

namespace Scope
variable (s : Scope) (x : Page)

abbrev box := max s.B x.root.N

structure Sound : Prop where
  sameR : x.rate.r = s.r
  sameW : x.rate.W = s.W
  large : highThreshold ≤ x.rate.r
  cutoff : threshold ≤ x.root.a.z.t
  base : baseline x.root.a.p x.rate.r x.rate.W ≤ s.B
  cap : x.rate.u ≤ x.rate.r*x.rate.W
  score : x.rate.u ≤ 2^x.rate.k * (2*x.rate.W)
  active : x.root.a.v.active ≤ 65*x.rate.u
  thin : x.root.a.Thin
  room : DualAxis.room x.rate.r x.rate.W x.rate.k * s.box x ≤ s.E

def admits (first : Page) (y : Page) : Prop :=
  y = first ∨ ∃ b : Archive, y = b.page ∧ Archive.Within s.E b ∧ s.Sound b.page

theorem Sound.size {s : Scope} {x : Page} (h : s.Sound x) : s.box x ≤ s.E :=
  (Nat.le_mul_of_pos_left _ (DualAxis.room_pos _ _ _)).trans h.room

theorem valid {s : Scope} {first y : Page} (h : s.Sound first) (a : s.admits first y) :
    s.Sound y := by
  rcases a with rfl | ⟨_,rfl,_,v⟩
  · exact h
  · exact v

end Scope
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
