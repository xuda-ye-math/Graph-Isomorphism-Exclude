module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutTransitPay
public import Isomorphism.LogSquared.FrameRAM.StackData
public import GIReduce.LogSquared.Positions.TreeCutPacket

@[expose] public section

/-! # A scalar subspace test using exactly one independent column frame -/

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
open GI.RAM.Auxiliary.SingleExponential BasisRAM
open scoped GI.LogSquared.Positions.Mixed.Stack

structure ColumnFrame where
  a : Junction
  F : Type
  [field : Field F]
  [finite : Finite F]
  [base : Algebra (ZMod a.q.p) F]
  e : ℕ
  b : Module.Basis (Fin e) (ZMod a.q.p) F
  t : Cut.Packet F a.next

attribute [instance] ColumnFrame.field ColumnFrame.finite ColumnFrame.base

namespace ColumnFrame
variable (d : ColumnFrame)
abbrev m := Cut.packetSize d.t d.a.q.p

def transit : Transit where
  a := d.a
  m := d.m
  X := Stack.Reply (Cut.hit d.t)
  j := Cut.packetJob d.t d.a.q.p
  bases := Cut.packetBases d.t d.a.q.p d.b
  scalar := Cut.packet_scalar d.t d.a.q.p

abbrev V := Stacks.Space d.F d.t.n d.t.r
abbrev act := d.a.act.comp d.t.H.subtype

theorem pos : 0 < d.m := Cut.packet_pos d.t d.a.q.p

theorem small : d.transit.bases.m ≤ d.transit.m ^ 2 := by
  have s : d.t.r ≤ d.m :=
    (Nat.le_mul_of_pos_right _ (d.t.pos.trans_le d.t.fit)).trans
      (Nat.le_mul_of_pos_left _ Module.finrank_pos)
  change d.t.r * d.t.r ≤ d.m ^ 2
  rw [sq]
  exact Nat.mul_le_mul s s

theorem stored (x : d.V) : Stacks.put d.b x = d.transit.before.put x :=
  Stacks.tower_eq d.b (Stacks.basis d.F d.t.n d.t.r) x

theorem faithful : Function.Injective d.transit.before.coeffMap := by
  intro x y he
  apply LinearMap.ext
  intro v
  apply d.t.hx
  have eq : d.t.x.comp x = d.t.x.comp y :=
    DFunLike.congr_fun (congrArg MulOpposite.unop he) d.transit.before.left
  exact DFunLike.congr_fun eq v

theorem exact : d.transit.before.solutions =
    {g | d.t.ρ.subspaces.act d.t.x.range g = d.t.y.range} :=
  Cut.hit_eq d.t

end ColumnFrame
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
