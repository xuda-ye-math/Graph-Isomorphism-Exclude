module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.LogSquared.BlockRAM.Ports

@[expose] public section

/-!
# The words and answers on each child channel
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

theorem start : x.startLog = [(vector x.probeQuery.word,vectorReply x.probeFrame x.probeReply)] :=
  rfl

theorem stop : x.lastLog = [(attach (attachmentWord x.attachment),x.word)] :=
  rfl

theorem lifted : x.relations.generators = x.baseChild.probeLift x.probeReply := by
  dsimp only [relations,probe,GI.LogSquared.Wide.VectorEntry.probeFragment,GI.LogSquared.Wide.VectorEntry.postprocess]
  erw [Query.run_bind,Query.run]
  exact x.A.clipRelations_eq x.S x.base _ (x.baseChild.probeLift_short x.probeReply x.probe_good)

variable (i j : x.I)

theorem empty_log (h : (x.sibling i j).trivial) : x.cellLog (i,j) = [] := by
  dsimp only [cellLog,pairsVisits,row,GI.LogSquared.Wide.VectorEntry.cellFragment]
  split
  · rfl
  · rename_i he
    exact (he h).elim

theorem one_log (h : ¬ (x.sibling i j).trivial) :
    x.cellLog (i,j) = [(vector (x.sibling i j).word,vectorReply (x.F i) (x.childReply i j h))] := by
  dsimp only [cellLog,pairsVisits,row,GI.LogSquared.Wide.VectorEntry.cellFragment]
  split
  · rename_i he
    exact (h he).elim
  · rfl

abbrev localReply : (x.F i).Raw := by
  classical
  exact if h : (x.sibling i j).trivial then
    (GI.Faithful.Ordinary.Frame.Enumeration.Transport.zeroPair (x.F i)
      (x.sibling i j).x (x.sibling i j).y).data
  else x.childReply i j h

theorem shift : (x.cells i j).data =
    GI.FiniteAlgebra.Dispatch.Result.shift (x.A.fix x.S i).subtype (x.A.align x.S i j)
      (x.localReply i j) := by
  dsimp only [cells,row,GI.LogSquared.Wide.VectorEntry.cellFragment]
  split
  · rename_i h
    rw [localReply,dite_eq_left (show (x.sibling i j).trivial from h)]
    rfl
  rename_i h
  have hn : ¬ (x.sibling i j).trivial := h
  rw [localReply,dite_eq_right hn]
  erw [Query.run_bind,Query.run]
  change GI.FiniteAlgebra.Dispatch.Result.shift _ _ ((x.F i).clip (x.childReply i j hn)).data = _
  rw [GI.Vector.Affine.Frame.clip_eq _ (x.child_good i j hn).2]
  rfl

end Scene

end GI.Quartic.Large.Linear.Jobs.VectorRAM.WideSplit
end
