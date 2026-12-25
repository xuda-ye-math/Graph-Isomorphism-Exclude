module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Principal.Leaves

@[expose] public section

/-!
# The installed vector algorithm from the two shared table routines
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
open GI.RAM.First.Quartic.Inflation.Affine.Terminal

theorem vector_of_render (compute : GI.Quartic.TableRAM.Lifted.ComputesAt GI.Quartic.OrdinaryRAM.Timing.work)
    (render : RelativeRendersAt) : ScriptFor main .vector :=
  vector_of_linear main compute (Screen.linear_of_render (Screen.Grid.computes main compute) render)

end GI.Quartic.Model.Reduced.Installed

