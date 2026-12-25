module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.LogSquared.BlockRAM.Traffic

@[expose] public section

/-!
# The action source and the exact auxiliary event stream

The source predicate remembers a successful split extraction. Only the
usual untagged vector packet is passed to the implementation.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3600
set_option maxHeartbeats 850000

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.WideSplit

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.Layers
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Scene

variable (x : Scene)

abbrev send (q : x.B.Child x.node) := (true :: x.a.W.input (x.B.next x.node q),x.a.W.result x.a.P x.a.f (x.B.next x.node q))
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

open GI.LogSquared.Feedback

theorem Scene.captures (x : Scene) (R : Stack.Rule)
    (hr : R x.parent.word x.events x.word) : x.a.Writes R x.z x.action := by
  refine ⟨x.events,?_,?_⟩
  · unfold Local.Capture
    rw [x.flattened]
    exact ⟨(x.action.visits x.a.f).map Sum.inl,by simp [Function.comp_def],by rw [List.flatMap_map]; rfl,
      by simp only [Stack.atNode,List.map_map]; rfl⟩
  · erw [x.c.input,x.answer,x.c.output]
    exact hr

end GI.Quartic.Large.Linear.Jobs.VectorRAM.WideSplit
end
