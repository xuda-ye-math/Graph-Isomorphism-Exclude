module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Receipts

@[expose] public section

/-!
# Generator bounds on raw replies before any clipping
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

abbrev unmarked := z.task.runLinear z.x.F z.q.inside z.active z.x.exact z.v
abbrev plainService := z.task.readMarked z.x.F z.q.inside z.active z.service
abbrev memoized := z.task.attachMemo z.x.F z.q.inside z.active z.service

theorem marked_trace :
    z.marks = (z.unmarked.requests z.plainService).map z.memoized :=
  z.task.stamped_trace z.x.F z.q.inside z.active z.x.exact z.v z.service

variable (hf : z.ShortValid)
include hf

theorem initial_answers :
    z.task.LinearBefore z.x.F z.q.inside z.active z.x.exact z.v z.plainService := by
  have hg := z.correct hf
  rw [z.marked_trace] at hg
  intro t ht h
  have hm := hg _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
  cases t with
  | compare | probe => exact hm.1
  | table => exact hm
  | preliminary y => exact (h y rfl).elim

open GI.FiniteAlgebra.Solvable

theorem compact_compare (a : z.Label) (x y : part a) :
    GI.Tables.Compact z.capacity (z.compared a x y) :=
  (z.childCorrect hf (z.ports.compare a x y)).2

theorem compact_probe (a : z.Label) :
    GI.Tables.Compact z.capacity (z.probed a) :=
  (z.childCorrect hf (z.ports.probe a)).2

theorem compact_chart (b : z.Probe) (v : z.Request) (h : z.Fits v)
    (hm : z.requestMark b v ∈ z.marks) :
    GI.Tables.Compact z.width (z.preliminary b v h) := by
  rw [z.marked_trace] at hm
  obtain ⟨t,ht,he⟩ := List.mem_map.mp hm
  have ht' : t = .preliminary v := congrArg Prod.fst he
  subst t
  have hb : z.task.saved z.x.F z.q.inside z.active z.service = b := congrArg Prod.snd he
  subst b
  have pre := z.initial_answers hf
  exact (z.childCorrect hf (z.ports.preliminary _ v h)
    (z.task.saved_valid z.x.F z.q.inside z.active z.x.exact z.v z.service pre v ht)
    (z.task.linear_ready z.x.F z.q.inside z.active z.x.exact z.v z.plainService pre v ht)).2

end Origin

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
