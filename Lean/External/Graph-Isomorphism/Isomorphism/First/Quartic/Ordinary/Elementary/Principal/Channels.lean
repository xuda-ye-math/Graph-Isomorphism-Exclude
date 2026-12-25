module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Events

@[expose] public section

/-!
# Raw child replies and the three physical channel identities
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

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

theorem children :
    z.issued.filterMap Sum.getLeft? = z.outcome.children := by
  rw [issued,List.filterMap_flatMap]
  exact (List.flatMap_congr fun t _ => z.event_left t).trans z.observations.2.1.symm

theorem queries :
    z.issued.flatMap (Wire.requests z.a.P z.a.f z.a.node) = z.outcome.queries := by
  rw [issued,List.flatMap_assoc]
  exact (List.flatMap_congr fun t _ => z.event_right t).trans z.observations.2.2.symm

theorem external (I : z.Table) : z.path (z.topMark I) = z.topLog I := by
  rw [path,Source.topMark,events,List.map_map]
  rfl

def childResult {α : Type} {good : α → Prop} {mass : ℕ}
    (p : z.a.B.Port z.a.node α good mass) : α :=
  cast p.result ((z.a.go p.child).run z.a.f)

theorem childCorrect (hf : z.ShortValid) {α : Type} {good : α → Prop} {mass : ℕ}
    (p : z.a.B.Port z.a.node α good mass) : good (z.childResult p) :=
  p.sound _ (z.a.P.correct _ z.a.f (program_correct z.a.S z.a.h z.a.T z.a.L)
    (fun t _ => hf t))

open GI.FiniteAlgebra.Solvable

abbrev compared (a : z.Label) (x y : part a) : z.Cell a :=
  z.childResult (z.ports.compare a x y)
abbrev probed (a : z.Label) : z.Probe := z.childResult (z.ports.probe a)
abbrev preliminary (b : z.Probe) (v : z.Request) (h : z.Fits v) : z.ChartAnswer :=
  z.childResult (z.ports.preliminary b v h)

/-- These identities concern the selected wire. The child and the value of
its recursive call are those of the actual marked controller. -/
structure Channels : Prop where
  compare : ∀ (a : z.Label) (x y : part a),
    z.message (.inl (z.ports.compare a x y).child) =
      (vectorAsk (z.compareWord a x y),Jobs.vectorReply (z.component a) (z.compared a x y))
  probe : ∀ a : z.Label, z.message (.inl (z.ports.probe a).child) =
    (vectorAsk (z.probe a),Jobs.response z.overKernel (z.probed a))
  chart : ∀ (b : z.Probe) (v : z.Request) (h : z.Fits v),
    z.message (.inl (z.ports.preliminary b v h).child) =
      (chartAsk (z.chartWord b v),Jobs.response z.Cover.subtype (z.preliminary b v h))

end Origin

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
