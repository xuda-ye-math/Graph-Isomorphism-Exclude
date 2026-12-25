module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Union

@[expose] public section

/-!
# Installing the three parts of the vector program

The common search, the primitive split script and the cyclic terminal
script suffice for all three call sites of the vector service.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

open GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image

variable {T : Endgame.Schedule}

theorem allows_term (d : ℕ) (hd : 5 ≤ d) (a : Invocation (T.site d hd)) :
    Ends a (T.terminal d hd a) (Allowed T) := by
  intro y s selected src
  exact .inl ⟨⟨d,hd,a,y,s,selected,src⟩,rfl⟩

theorem allows_split (a : Invocation U) : Splits a (Allowed T) := by
  intro z hz c r selected
  obtain ⟨l,trace,ok⟩ := Split.splits a z hz c r selected
  exact ⟨l,trace,.inr ok⟩

end GI.Quartic.Large.Linear.Jobs.VectorRAM

namespace GI.Quartic.Model.Reduced.Installed

open GI.Quartic.Large.Linear.Jobs.VectorRAM

theorem vector_of_core (main : GI.CFSG.Factors) (walk : Core.Computes)
    (stop : Endgame.Plays (Endgame.actual main)) (divide : Division) :
    ScriptFor main .vector := by
  apply vector_of_branches main (union_play walk stop divide)
  · intro d hd a y s h src
    exact .inl ⟨⟨d,hd,a,y,s,h,src⟩,rfl⟩
  · exact fun _ _ a => allows_split a

end GI.Quartic.Model.Reduced.Installed
