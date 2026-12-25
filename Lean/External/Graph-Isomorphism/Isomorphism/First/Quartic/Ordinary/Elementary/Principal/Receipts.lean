module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Channels

@[expose] public section

/-!
# Exact clipping and dispatch of each physical reply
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

private theorem trimmed {α : Type} {good : α → Prop} {mass : ℕ} {guard : Prop}
    (p : z.a.B.Port z.a.node α good mass) (post : α → α) (hp : ∀ y, good y → good (post y)) :
    (GI.Tasks.Branch.Port.trim (guard := guard) z.a.go post hp p).body.run z.a.f =
      post (z.childResult p) := by
  simp only [GI.Tasks.Branch.Port.trim,Query.run_bind,Query.run,childResult]

theorem compare_eq (a : z.Label) (x y : part a) :
    z.service (z.compareMark a x y) =
      Linked.Input.clip z.capacity (z.compared a x y) :=
  z.trimmed (guard := True) (z.ports.compare a x y) (Linked.Input.clip z.capacity)
    (fun _ h => by erw [Linked.Input.clip_eq _ h.2]; exact h)

theorem probe_eq :
    z.service z.probeMark = Linked.Input.clip z.capacity (z.probed z.base) :=
  z.trimmed (guard := True) (z.ports.probe z.base) (Linked.Input.clip z.capacity)
    (fun _ h => by erw [Linked.Input.clip_eq _ h.2]; exact h)

theorem chart_eq (b : z.Probe) (v : z.Request) (h : z.Fits v) :
    z.service (z.requestMark b v) =
      Linked.Input.clip z.width (z.preliminary b v h) := by
  change (z.task.preliminaryPart z.x.F z.q.inside z.active z.x.exact z.a.go
    z.ports z.a.t.rates b v).body.run z.a.f = _
  unfold Task.preliminaryPart
  erw [dite_eq_left h]
  exact z.trimmed (guard := z.Fits v) (z.ports.preliminary b v h)
    (Linked.Input.clip z.width)
    (fun _ hs hb hr => by erw [Linked.Input.clip_eq _ (hs hb hr).2]; exact hs hb hr)

def delivery (hw : z.Channels) : Delivery z.toSource where
  answer := z.service
  path := z.path
  table I := ⟨z.external I,rfl⟩
  probe := ⟨z.probed z.base,congrArg (fun x => [x]) (hw.probe z.base),z.probe_eq⟩
  preliminary b v h := by
    refine ⟨z.preliminary b v h,?_,z.chart_eq b v h⟩
    dsimp only [path,Source.requestMark,events]
    erw [dite_eq_left h]
    exact congrArg (fun x => [x]) (hw.chart b v h)
  compare a x y :=
    ⟨z.compared a x y,congrArg (fun u => [u]) (hw.compare a x y),z.compare_eq a x y⟩

end Origin

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
