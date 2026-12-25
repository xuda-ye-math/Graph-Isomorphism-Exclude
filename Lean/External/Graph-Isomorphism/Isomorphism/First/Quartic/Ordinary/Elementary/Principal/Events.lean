module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Dispatch

@[expose] public section

/-!
# The exact child and external events at each marked ticket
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

abbrev Event := Wire.Label z.a.B (z.a.R.Request z.a.t.rules) z.a.node

def events : z.Mark → List z.Event
  | (.compare a x y,_) => [.inl (z.ports.compare a x y).child]
  | (.probe a,_) => [.inl (z.ports.probe a).child]
  | (.table I,_) => ((z.actualTable I).requests z.a.f).map Sum.inr
  | (.preliminary v,b) =>
    letI : Decidable (z.Fits v) := by unfold Source.Fits Task.LinearFits; infer_instance
    if h : z.Fits v then [.inl (z.ports.preliminary b v h).child] else []

def issued := z.marks.flatMap z.events

def message (u : z.Event) : Bits × Bits :=
  (z.a.visible.ask z.a.node u,z.a.visible.reply z.a.P z.a.f z.a.node u)

def path (t : z.Mark) := (z.events t).map z.message

theorem actual_path : z.issued.map z.message = z.marks.flatMap z.path := by
  rw [issued,List.map_flatMap]
  rfl

theorem table_left {α : Type*} {β : Type} (l : List β) :
    (l.map (Sum.inr (α := α))).filterMap Sum.getLeft? = [] := by
  induction l with
  | nil => rfl
  | cons _ l ih => exact ih

theorem table_right (l : List (z.a.R.Request z.a.t.rules)) :
    (l.map Sum.inr).flatMap (Wire.requests z.a.P z.a.f z.a.node) = l := by
  induction l with
  | nil => rfl
  | cons b l ih => exact congrArg (b :: ·) ih

theorem event_left (t : z.Mark) :
    (z.events t).filterMap Sum.getLeft? = (z.series.part t).visits z.a.f := by
  rcases t with ⟨t,b⟩
  cases t with
  | compare | probe => rfl
  | table I => exact table_left _
  | preliminary v =>
    change _ = (z.task.preliminaryPart z.x.F z.q.inside z.active z.x.exact z.a.go
      z.ports z.a.t.rates b v).visits z.a.f
    by_cases h : z.task.LinearFits z.x.F z.q.inside z.active v <;>
      simp only [events,Source.Fits,Task.preliminaryPart,h,↓reduceDIte] <;> rfl

theorem event_right (t : z.Mark) :
    (z.events t).flatMap (Wire.requests z.a.P z.a.f z.a.node) =
      (z.series.part t).body.requests z.a.f := by
  rcases t with ⟨t,b⟩
  cases t with
  | compare | probe =>
    dsimp only [events,List.flatMap_cons,List.flatMap_nil,series,Task.raisedSeries,
      Task.comparePart,Task.probePart,GI.Tasks.Branch.Port.trim]
    rw [Query.requests_bind,Query.requests]
    rfl
  | table I => exact z.table_right _
  | preliminary v =>
    change _ = (z.task.preliminaryPart z.x.F z.q.inside z.active z.x.exact z.a.go
      z.ports z.a.t.rates b v).body.requests z.a.f
    by_cases h : z.task.LinearFits z.x.F z.q.inside z.active v <;>
      simp only [events,Source.Fits,Task.preliminaryPart,h,↓reduceDIte]
    · dsimp only [GI.Tasks.Branch.Port.trim]
      rw [Query.requests_bind,Query.requests]
      rfl
    · rfl

end Origin

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
