module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Step
public import Isomorphism.Quartic.Model.Budgeted.Installed

@[expose] public section

/-!
# All installed auxiliary actions preserve pointwise lifts

All parameters of the prepared installation are arbitrary. In
particular, no positivity assumption on the table-rate parameter
or on the order of a concrete group is needed at this interface.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Model.Installed

open GI.RAM GI.Quartic.OrdinaryRAM GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration

variable (base : Raised.Plan) (k : ℕ) (main : GI.CFSG.Factors) (op : ℕ)
    {d : ℕ} {hd : 5 ≤ d}

theorem sources_clear {j : GI.Faithful.Internal d} (R : Frame j) (he : R.Exact) (hm : 0 < R.taskMass) :
    (sources base k main op d hd R he hm).Clear := by
  unfold sources
  apply Prepared.withTables_clear

variable (a : Invocation (install main (sources base k main op) d hd))

theorem auxiliary_step : a.AuxiliaryStep (fun _ => True) :=
  a.auxiliary_of_clear (sources_clear base k main op a.R a.he a.hm)

end GI.Quartic.Model.Installed
