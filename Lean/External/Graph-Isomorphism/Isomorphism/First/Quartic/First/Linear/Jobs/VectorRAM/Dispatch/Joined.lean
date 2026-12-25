module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Dispatch.Installed
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Dispatch.Choose

@[expose] public section

/-!
# The two continuations of the installed vector script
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

open VectorRAM.Endgame

theorem vector_of_stages
    (linear : Screen.LinearStage (Scene.setup (main := main)))
    (seed : Screen.SeedStage (Scene.setup (main := main))) :
    ScriptFor main .vector :=
  vector_of_simple main (Screen.execute linear seed)

end GI.Quartic.Model.Reduced.Installed

