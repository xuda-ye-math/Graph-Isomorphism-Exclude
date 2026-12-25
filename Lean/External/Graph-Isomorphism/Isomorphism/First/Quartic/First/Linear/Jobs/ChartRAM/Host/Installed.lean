module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Enumeration.Table.Computes
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Host.Both
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Host.OrbitDisplay
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Host.PrincipalDisplay
public import Isomorphism.First.Quartic.First.Linear.Jobs.Reach.Dispatch
public import Isomorphism.Quartic.Model.Reduced.Active
public import Isomorphism.Quartic.Model.Reduced.Scripts

@[expose] public section

/-!
# One chart implementation at the installed family

Reachability supplies the saved principal probe. The orbit case has
no such premise. The formula and the visible source relation are
chosen before the degree, frame, and mixed invocation.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Model.Reduced.Installed

open GI.RAM GI.Faithful.Ordinary GI.Quartic.OrdinaryRAM
open GI.Faithful.Ordinary.Frame.Enumeration.Model (enough)
open GI.RAM.First.Quartic.Inflation.Solvable (solver)
open GI.Quartic.Model.Installed (localPlan probe_valid)
open GI.Quartic.Large.Linear GI.Quartic.Large.Linear.Jobs

variable (main : GI.CFSG.Factors)

set_option maxHeartbeats 950000 in
theorem chart_of_tables (table : TableRAM.EnumerationComputes (activeTables main) GI.Quartic.OrdinaryRAM.Timing.work) :
    ScriptFor main .chart := by
  refine ⟨ChartRAM.Supports (activeTables main),
    ChartRAM.plays _ (Engine.traversal solver) table,?_⟩
  intro d hd a z hz _ tag
  let U := installedAt main d hd
  have large := enough (localPlan base 0 0 d) 0
  refine ChartRAM.Host.both a.I a.P a.f a.reached _ ?_ ?_ z hz tag
  · intro L b y hy path node reached
    have hb := probe_valid base 0 main 0 a L b y hy path reached
    exact ChartRAM.Host.principal_display U.S U.h.paths large (U.h.late a.j)
      a.P a.f a.hf L b y hy path hb (activeTables main) rfl HEq.rfl
  intro o node _
  exact ChartRAM.Host.orbit_display U.S U.h.paths large (U.h.late a.j)
    a.P a.f a.hf o (activeTables main) rfl HEq.rfl

end GI.Quartic.Model.Reduced.Installed
