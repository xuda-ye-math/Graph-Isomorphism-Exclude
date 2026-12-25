module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Compact
public import Isomorphism.First.Quartic.Ordinary.Elementary.Cost.Arms

@[expose] public section

/-!
# A fixed polynomial bound on every physical answer in the principal log
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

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

abbrev counts := z.task.linearCounts z.x.F z.q.inside z.active
abbrev log := z.issued.map z.message

theorem log_length : (z.log).length ≤ ElementaryControl.events z.a := by
  rw [log,List.length_map]
  apply Cost.count_log z.live z.branch
  · exact z.children.trans (congrArg Outcome.children z.observed).symm
  · exact z.queries.trans (congrArg Outcome.queries z.observed).symm

variable {layer : Routine} {N : ℕ} (res : Cost.Resources z.a layer N)
include res

theorem degree_bound : z.capacity ≤ Cost.width z.a.t N :=
  z.counts.bounds.2.1.trans (res.linear z.x z.q z.active)

theorem chart_bound : z.width ≤ Cost.width z.a.t N :=
  z.counts.bounds.2.2.2.2.2.2.trans (res.linear z.x z.q z.active)

variable (hw : z.Channels)
include hw

theorem single_length (t : z.Mark) (ht : t ∈ z.marks)
    (u : z.Event) (hu : u ∈ z.events t) :
    (z.message u).2.length ≤ Cost.allowance z.a.t N := by
  rcases t with ⟨t,b⟩
  cases t with
  | compare a x y =>
    rw [events,List.mem_singleton] at hu
    rw [hu,hw.compare]
    exact Cost.response_le (Jobs.cover (z.component a)) (z.compared a x y)
      (z.compact_compare res.valid a x y) (z.degree_bound res)
  | probe a =>
    rw [events,List.mem_singleton] at hu
    rw [hu,hw.probe]
    exact Cost.response_le z.overKernel (z.probed a) (z.compact_probe res.valid a)
      (z.degree_bound res)
  | table I =>
    rw [events] at hu
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hu
    exact (res.ordinary q).trans Cost.ordinal_le
  | preliminary v =>
    have h : z.Fits v := z.guards _ ht
    dsimp only [events] at hu
    erw [dite_eq_left h,List.mem_singleton] at hu
    rw [hu,hw.chart]
    exact Cost.response_le z.Cover.subtype (z.preliminary b v h)
      (z.compact_chart res.valid b v h ht) (z.chart_bound res)

theorem reply_length (w : Bits × Bits) (h : w ∈ z.log) :
    w.2.length ≤ Cost.allowance z.a.t N := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  obtain ⟨t,ht,hm⟩ := List.mem_flatMap.mp hu
  exact z.single_length res hw t ht u hm

end Origin

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
