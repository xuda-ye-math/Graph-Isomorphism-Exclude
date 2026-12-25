module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Uniform
public import GIReduce.Bound.Enumeration.Ordinary.Model
public import GITheory.FPT.Classification
public import GIReduce.Bound.Enumeration.Ordinary.Installed
public import Isomorphism.First.Quartic.Ordinary.Residual.Funded

@[expose] public section

/-!
# Root data for the installed table solver

Keep the prepared inputs until the physical program and its local
specifications have been constructed. Immediately passing to active
actions would erase the root records used to identify the subsequent
calls and their payloads.
-/

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Model.Installed

open GI.Bound GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Faithful.Ordinary.Frame.Enumeration.Model
  (core bounds enough budgetGrants tableCalls installed)
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.Quartic.OrdinaryRAM (Sources actions)
open GI.Quartic.OrdinaryRAM.Components (tariff)

variable (base : Raised.Plan) (k : ℕ) (main : GI.CFSG.Factors) (op : ℕ)

abbrev work := Threshold.work (Row.Enumeration.base op) (Row.Enumeration.time op) (Row.Enumeration.count op)
abbrev bound := AffineSolve.Enumeration.cap (Row.Enumeration.count op)
abbrev rates := AffineSolve.Enumeration.rates (Row.Enumeration.base op)
abbrev calls := tableCalls (Row.Enumeration.publicFamily op)
abbrev localPlan := tariff base k Relative.corePrice (work op) (rates op) (calls op)

def sources {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime] : Sources (localPlan base k op) k := by
  intro d hd j R _ _
  let b := localPlan base k op d
  let S := core b k main hd
  let g := budgetGrants base k Relative.corePrice (work op) (calls op d) (rates op) j
  exact Prepared.inputs S (bounds b k) (enough b k) g
    (Prepared.withTables S (bounds b k) (enough b k) g (Row.Enumeration.provider main op hd)
      (Row.Enumeration.uniform op hd))

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

/-- The active actions are precisely those of the original solver. -/
theorem actions_eq :
    actions (sources base k main op) = installed base k main op := rfl

end GI.Quartic.Model.Installed
