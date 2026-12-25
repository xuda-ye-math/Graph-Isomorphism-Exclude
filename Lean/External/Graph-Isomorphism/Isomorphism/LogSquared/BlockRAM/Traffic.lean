module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.LogSquared.BlockRAM.Chain

@[expose] public section

/-!
# Every short request belongs to a visited child

Neither clipping the current vector pair nor assembling the attachment
issues any direct request. This accounts for the exact order of the
short requests even when a zero pair omits a child.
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

theorem probe_requests :
    x.probe.body.requests x.a.f = x.probeVisits.flatMap x.localCallsAt := by
  dsimp only [probe,probeVisits,GI.LogSquared.Wide.VectorEntry.probeFragment,GI.LogSquared.Wide.VectorEntry.postprocess]
  simp only [Query.requests_bind,Query.requests,List.append_nil,List.flatMap_singleton]

theorem row_requests (i j : x.I) :
    (x.row i j).body.requests x.a.f = ((x.row i j).visits x.a.f).flatMap x.localCallsAt := by
  dsimp only [row,GI.LogSquared.Wide.VectorEntry.cellFragment]
  split
  · rfl
  erw [Query.requests_bind,Query.requests,List.append_nil,List.flatMap_singleton]

theorem next_requests (q : Script.Ask x.N x.I) :
    (x.series.apply q).requests x.a.f =
      ((x.series.piece q).visits x.a.f).flatMap x.localCallsAt := by
  rcases q with (⟨i,j⟩|m)
  · exact x.row_requests i j
  dsimp only [series,stage,GI.LogSquared.Wide.VectorEntry.Batch.apply,GI.LogSquared.Wide.VectorEntry.Ordered.series,GI.LogSquared.Wide.direct]
  simp only [Query.requests_bind,Query.requests,List.append_nil,List.flatMap_singleton]

theorem flattened : x.action.body.requests x.a.f =
    (x.action.visits x.a.f).flatMap x.localCallsAt := by
  change _ = (x.probeVisits ++ x.turns.flatMap (fun q => (x.series.piece q).visits x.a.f)).flatMap _
  rw [x.requests,List.flatMap_append,List.flatMap_assoc,x.probe_requests]
  exact congrArg (fun l => x.probeVisits.flatMap x.localCallsAt ++ l)
    (congrArg (fun f => x.turns.flatMap f) (funext x.next_requests))

end Scene

end GI.Quartic.Large.Linear.Jobs.VectorRAM.WideSplit
end
