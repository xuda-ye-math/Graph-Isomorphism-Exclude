module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Dispatch.Screen
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Cycle.Installed

@[expose] public section

/-!
# The vector script reduced to simple affine stages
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

theorem vector_of_simple (leaf : Screen.Executes (Scene.setup (main := main))) :
    ScriptFor main .vector :=
  vector_of_large_terminal main (Screen.overflow leaf)

end GI.Quartic.Model.Reduced.Installed

