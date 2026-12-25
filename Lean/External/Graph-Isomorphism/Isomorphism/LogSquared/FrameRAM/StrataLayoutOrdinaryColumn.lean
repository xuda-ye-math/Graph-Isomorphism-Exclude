module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinary
public import Isomorphism.LogSquared.FrameRAM.ColumnRead

@[expose] public section

/-! # One coefficient gives an ordinary comparison within the prime dimension -/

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

namespace Comparison
variable (t : Comparison)
abbrev source : Session := ⟨t.a,t.j.H,t.j.incl,t.j.injective,t.j.seeds⟩
variable (pos : 0 < t.m)
def first (h : 0 < t.m) : Fin t.node.B.m := ⟨0,Node.Column.positive t.node h⟩
def reduce (h : 0 < t.m) : Ordinary t.source where
  d := Node.Column.chart t.node (t.first h)
  ρ := Node.Column.action t.node (t.first h)
  x := Node.Column.endpoint t.node (t.first h) t.node.left
  y := Node.Column.endpoint t.node (t.first h) t.node.right

theorem equivalent (h : t.node.Thin) : (t.reduce pos).hit = t.node.solutions :=
  Node.Column.exact _ _ h

theorem bound_price (h : t.node.Thin) : (t.reduce pos).price ≤ t.bound := by
  apply Nat.mul_le_mul_left
  rw [Ordinary.charge]
  exact (Nat.mul_le_mul_left t.bases.e (Node.Column.cost t.node (t.first pos) h
    t.node.left)).trans (by
      change (Plane.source t.node).e * _ ≤ t.m
      rw [← Plane.degree (Plane.source t.node)]
      exact t.j.size.le)

end Comparison
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
