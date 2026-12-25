module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Channels

@[expose] public section

/-!
# Separating the installed packet layout from evaluation of recursive calls
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype


open Layers GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Enumeration

namespace Origin

variable (z : Origin)

open GI.FiniteAlgebra.Solvable

def PortView {α : Type} {good : α → Prop} {mass : ℕ}
    (p : z.a.B.Port z.a.node α good mass) (input : Bits) (reply : α → Bits) : Prop :=
  true :: z.a.visible.input (z.a.B.next z.a.node p.child) = input ∧
  ∀ y, z.a.visible.output (z.a.B.next z.a.node p.child) y = reply (cast p.result y)

theorem port_message {α : Type} {good : α → Prop} {mass : ℕ}
    (p : z.a.B.Port z.a.node α good mass) (input : Bits) (reply : α → Bits)
    (h : z.PortView p input reply) :
    z.message (.inl p.child) = (input,reply (z.childResult p)) :=
  Prod.ext h.1 (h.2 ((z.a.go p.child).run z.a.f))

theorem channels
    (cmp : ∀ (a : z.Label) (x y : part a), z.PortView (z.ports.compare a x y)
      (vectorAsk (z.compareWord a x y)) (Jobs.vectorReply (z.component a)))
    (probe : ∀ a : z.Label, z.PortView (z.ports.probe a)
      (vectorAsk (z.probe a)) (Jobs.response z.overKernel))
    (chart : ∀ (b : z.Probe) (v : z.Request) (h : z.Fits v),
      z.PortView (z.ports.preliminary b v h)
        (chartAsk (z.chartWord b v)) (Jobs.response z.Cover.subtype)) : z.Channels :=
  ⟨fun a x y => z.port_message _ _ _ (cmp a x y),
    fun a => z.port_message _ _ _ (probe a),fun b v h => z.port_message _ _ _ (chart b v h)⟩


theorem packet_channels
    (cmp : ∀ (a : z.Label) (x y : part a), z.PortView (z.ports.compare a x y)
      (vectorAsk (z.compareWord a x y)) (Jobs.vectorReply (z.component a)))
    (probe : ∀ a : z.Label, z.PortView (z.ports.probe a)
      (vectorAsk (z.probe a)) (Jobs.vectorReply (z.probeFrame a)))
    (chart : ∀ (b : z.Probe) (v : z.Request) (h : z.Fits v),
      z.PortView (z.ports.preliminary b v h)
        (chartAsk (z.chartWord b v)) (Jobs.chartReply (z.direct b))) : z.Channels := by
  apply z.channels cmp
  · intro a
    exact ⟨(probe a).1,fun w => ((probe a).2 w).trans (z.probe_reply a _)⟩
  · intro b v h
    exact ⟨(chart b v h).1,fun w => ((chart b v h).2 w).trans (z.reply_eq b _)⟩

end Origin

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
