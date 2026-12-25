module

public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryReadable
public import Isomorphism.LogSquared.FrameRAM.StrataLayoutOrdinaryReturn

@[expose] public section

/-! # One child solves a live ordinary problem with scalar kernel -/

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

variable {α : Type} {Γ : Formula.Context α} {s : α → Session}
    {d : ∀ i, Ordinary (s i)}
variable (r : Read Γ d) (h : ∀ i, (d i).Live) (a : ∀ i, (d i).Scalar)
include r

theorem Read.packetBill : Session.Bill Γ s (fun i => ((d i).column (h i) (a i)).m)
    (fun i => (d i).hit) := by
  constructor
  intro c w N U hn b bound f
  have z := (r.readable h a).compare r.src.joint hn f b bound
  apply Session.returnRange
  exact Response.change z (fun i => (d i).matching (h i) (a i))

include h a in
theorem Read.scalar : Session.Bill Γ s (fun i => (d i).work) (fun i => (d i).hit) :=
  (r.packetBill h a).widen (fun i => ((d i).extent (h i) (a i)).le)

end Ordinary
end Layout

end GI.LogSquared.FrameRAM.ListedPair.Strata
end
