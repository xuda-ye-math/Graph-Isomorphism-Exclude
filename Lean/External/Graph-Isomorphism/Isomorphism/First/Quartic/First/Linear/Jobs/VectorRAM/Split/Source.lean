module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Split.Traffic

@[expose] public section

/-!
# The action source and the exact auxiliary event stream

The source predicate remembers a successful split extraction. Only the
usual untagged vector packet is passed to the implementation.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Split

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.Layers
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Scene

variable (x : Scene)

abbrev send (q : x.B.Child x.node) := io x.a x.z (.inl q)
abbrev word := vectorReply x.N x.result
abbrev events := (x.action.visits x.a.f).map x.send

def sample : Layers.Source := ⟨x.d,x.hd,x.parent.word,x.word,x.events⟩

abbrev startLog := x.probeVisits.map x.send
abbrev cellLog (p : x.I × x.I) := (x.pairsVisits p).map x.send
abbrev lastLog := [x.send x.finalPort.child]

theorem log :
    x.sample.log = x.startLog ++ (x.script.flatMap x.cellLog ++ x.lastLog) := by
  change x.events = _
  unfold events
  rw [x.visits,leaves,List.map_append,List.map_append,List.map_flatMap]
  rfl

end Scene

def Supports (s : Layers.Source) : Prop := ∃ x : Scene, s = x.sample

theorem Scene.captures (x : Scene) : Captures x.a x.z x.action Supports := by
  refine ⟨x.events,⟨(x.action.visits x.a.f).map Sum.inl,?_,?_,?_⟩,x,?_⟩
  · rw [List.map_map]
    rfl
  · simp [Function.comp_def]
  · rw [List.flatMap_map]
    exact x.flattened.symm
  erw [x.c.input,x.answer,x.c.output]
  rfl

theorem splits {d e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    (a : Invocation U) : Splits a Supports := by
  intro z _ c r h
  exact (Scene.mk d hd t e k U a z c r h).captures

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Split
