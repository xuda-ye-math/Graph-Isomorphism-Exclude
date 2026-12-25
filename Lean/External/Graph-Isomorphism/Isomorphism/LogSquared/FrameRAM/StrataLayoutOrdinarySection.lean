module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryCheck
public import Isomorphism.LogSquared.FrameRAM.PlaneImages
public import GIReduce.LogSquared.Positions.TreeCutPrice

@[expose] public section

/-! # The quotient and the intersection on a stable subspace -/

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
open GI.RAM.Auxiliary.SingleExponential
open GI.FiniteAlgebra.Dispatch GI.Position.Batches.Mixed
open GI.FiniteAlgebra Module
namespace Ordinary
variable {s : Session} (t : Ordinary s) (u : t.d.Flat)

abbrev cover := Cut.coverOf t.ρ
abbrev Stable := t.cover.Stable u.U
abbrev topSet := Cut.labels t.cover (t.x.U ⊔ u.U) (t.y.U ⊔ u.U)
abbrev botSet := Cut.labels t.cover (t.x.U ⊓ u.U) (t.y.U ⊓ u.U)
abbrev both := t.botSet u ∩ t.topSet u

variable (h : t.Stable u)
def above : Ordinary s where
  d := u.up
  ρ := Cut.projective (t.cover.quotient h)
  x := u.image t.x
  y := u.image t.y

def below : Ordinary s where
  d := u.inside
  ρ := Cut.projective (t.cover.inside h)
  x := u.restrict (u.meet t.x)
  y := u.restrict (u.meet t.y)

theorem high : (t.above u h).hit = t.topSet u :=
  Cut.sum_labels t.cover (X := t.x.U) (Y := t.y.U) h

theorem low : (t.below u h).hit = t.botSet u :=
  Cut.slice_labels t.cover (X := t.x.U) (Y := t.y.U) h

include h in
theorem needs : t.hit ⊆ t.both u := by
  intro g hg
  have e : t.cover.move t.x.U g = t.y.U := hg
  constructor
  · change t.cover.move (t.x.U ⊓ u.U) g = t.y.U ⊓ u.U
    rw [t.cover.move_inf,e,h g]
  change t.cover.move (t.x.U ⊔ u.U) g = t.y.U ⊔ u.U
  rw [t.cover.move_sup,e,h g]

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
