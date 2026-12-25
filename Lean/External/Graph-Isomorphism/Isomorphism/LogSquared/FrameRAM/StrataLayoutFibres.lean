module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutBoard
public import GIReduce.LogSquared.Positions.TreeDualBridgeBase
public import Isomorphism.LogSquared.FrameRAM.LocalCollapse

@[expose] public section

/-! # Canonical sections of a displayed child and generators for its hidden axes -/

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

variable (q : Board)

abbrev Image := q.s.P × ∀ i, q.d.T i

abbrev imageMap : q.G →* q.Image := inflate q.d.b q.s.P

abbrev fibres (j : q.d.I) : Collapse (q.d.A j) (q.d.T j) :=
  ⟨q.d.labels j,(q.d.b j).tag.pair.simple,(q.d.b j).tag.pair.simple_onto⟩

abbrev first (j : q.d.I) := (q.fibres j).rep

abbrev choose (x : q.Image) : q.G := (x.1,fun j => q.first j (x.2 j))

theorem section_eq (x : q.Image) : q.imageMap (q.choose x) = x :=
  Prod.ext rfl (funext fun j => (q.fibres j).right _)

abbrev adjust := axisCorrection q.d.b q.first

abbrev spur (j : q.d.I) (x : q.d.A j) : q.G := (1,Pi.mulSingle j (q.adjust j x))

def axes := q.d.sites.rows.flatMap fun j => (q.d.labels j).rows.map (q.spur j)

theorem axes_eq : listGroup q.axes = q.imageMap.ker := by
  have k : q.axes = jointDefects q.s.P q.d.b q.first q.d.sites q.d.labels := by
    unfold axes jointDefects residuals
    rw [List.map_flatMap]
    exact congrArg (fun f => q.d.sites.rows.flatMap f)
      (funext fun _ => (List.map_map ..).symm)
  rw [k]
  exact jointDefects_eq _ _ _ (fun j x => (q.fibres j).right x) _ _

end Board
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
