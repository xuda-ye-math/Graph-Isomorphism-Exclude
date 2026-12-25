module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Comparisons.Exit
public import Isomorphism.First.Quartic.Ordinary.Comparisons.Early
public import Isomorphism.First.Quartic.Ordinary.Comparisons.Late

@[expose] public section

/-!
# One exit engine for the three row routes

An early projection uses the ticket domain itself. Both late projections
use the substituted domain, which accounts for a possible duplication.
Neither case needs an estimate on the number of generators in the coset
passed to the projection.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Invocation

open GI.RAM GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Quartic.Large.Linear
open Regular.Comparison

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    (a : Invocation U) (y : Mixed.Ticket a.R e) (hN : a.credit ≤ N)
    (W : GI.Quartic.Large.Linear.Engine.Traversal) (m : ℕ)

include hN

theorem earlyExits (w : GeneratorCoset (y.job.cover.group × y.job.cover.group))
    (q : (Early.plan (a.site y) w).Ticket) :
    ((Early.plan (a.site y) w).exit q).Prepared (Regular.Exit.engine W m (rowExitPower t)) m N :=
  a.rowExit_prepared y hN (Early.exit (a.site y) w q) (le_max_left _ _) W m

theorem lateExits (x : Late (a.site y)) (q : x.plan.Ticket) :
    (x.plan.exit q).Prepared (Regular.Exit.engine W m (rowExitPower t)) m N :=
  a.rowExit_prepared y hN (x.exit q) (le_max_right _ _) W m

end GI.Quartic.OrdinaryRAM.Invocation
