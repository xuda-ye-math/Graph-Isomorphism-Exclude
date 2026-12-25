module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Dispatch.Seed
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Dispatch.Joined

@[expose] public section

/-!
# Reduction to the principal continuation and the projected table evaluator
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

theorem vector_of_linear (compute : GI.Quartic.TableRAM.Lifted.ComputesAt GI.Quartic.OrdinaryRAM.Timing.work)
    (linear : Screen.LinearStage (Scene.setup (main := main))) :
    ScriptFor main .vector :=
  vector_of_stages main linear (Screen.Grid.seed (Screen.Grid.computes main compute))

end GI.Quartic.Model.Reduced.Installed

