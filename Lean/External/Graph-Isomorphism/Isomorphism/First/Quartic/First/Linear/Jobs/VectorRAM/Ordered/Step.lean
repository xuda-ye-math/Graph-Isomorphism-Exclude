module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Ordered.Program

@[expose] public section

/-!
# Separating one core step from the affine terminal

The two arguments have disjoint responsibilities. One reads a state
and performs a single round. The other handles the large-index affine
case after the final state has already produced cyclic lifts.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Model.Reduced.Installed

open GI.RAM GI.Quartic.OrdinaryRAM GI.Quartic.Large.Linear.Jobs
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Faithful.Ordinary.Frame.Enumeration.Model (plan width budgetGrants)
open GI.Quartic.Model.Installed (localPlan)
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal

variable (main : GI.CFSG.Factors)

open GI.Quartic.Large.Linear.Jobs.VectorRAM

theorem vector_of_program (walk : VectorRAM.Core.Program) (large : Endgame.Overflow main) :
    ScriptFor main .vector := by
  refine ⟨Ordered.Used (Endgame.actual main),
    Ordered.program walk (Endgame.choose Endgame.small_terminal large),?_⟩
  intro d hd a z hz live tag
  obtain ⟨l,trace,ok⟩ := (vector_allowed main a).dispatch z hz live tag
    (a.reached_order (vector_order main a) z hz)
  exact ⟨l,trace,ok,Ordered.packet a (vector_order main a) hz tag⟩

theorem vector_of_round (advance : VectorRAM.Core.Round) (large : Endgame.Overflow main) :
    ScriptFor main .vector :=
  vector_of_program main (VectorRAM.Core.of_round advance) large

end GI.Quartic.Model.Reduced.Installed
