module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Split.Ports

@[expose] public section

/-!
# The words and answers on each child channel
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

theorem start : x.startLog = [(vector x.probeQuery.word,vectorReply x.probeFrame x.probeReply)] :=
  rfl

theorem stop : x.lastLog = [(attach (attachmentWord x.attachment),x.word)] :=
  rfl

theorem lifted : x.relations.generators = x.baseChild.probeLift x.probeReply := by
  dsimp only [relations,probe,probeFragment,Branch.Port.fragment]
  erw [Query.run_bind,Query.run,Query.run_bind,Query.run]
  exact x.A.clipRelations_eq x.S x.base _ (x.baseChild.probeLift_short x.probeReply x.probe_good)

variable (i j : x.I)

theorem empty_log (h : (x.sibling i j).trivial) : x.cellLog (i,j) = [] := by
  dsimp only [cellLog,pairsVisits,row,cellFragment]
  split
  · rfl
  · rename_i he
    exact (he h).elim

theorem one_log (h : ¬ (x.sibling i j).trivial) :
    x.cellLog (i,j) = [(vector (x.sibling i j).word,vectorReply (x.F i) (x.childReply i j h))] := by
  dsimp only [cellLog,pairsVisits,row,cellFragment]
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
  dsimp only [cells,row,cellFragment]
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

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Split
