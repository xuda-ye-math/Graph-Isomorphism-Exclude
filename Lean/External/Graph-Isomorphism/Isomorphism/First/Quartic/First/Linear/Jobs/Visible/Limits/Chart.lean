module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Limits.Vector
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Limits.Principal
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Limits.Orbit

@[expose] public section

/-!
# Expanding the actions on both types of chart

Semantic validity at the two ports can require hypotheses about
earlier replies. The concrete actions pack their result without
testing those hypotheses. We use this stronger invariant on all
installed addresses.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.Visible.Limits

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    (a : Invocation U)

theorem principal_short (hn : a.credit ≤ N) (L : First a.R t hd k) (b : L.Saved) (y : L.Chart)
    (hy : L.fits y) (h : L.reached (e := e) (.preliminary b y hy)) :
    Short a (answerBound t e N) (atFirst L (.preliminary b y hy) h) := by
  let z := atFirst L (.preliminary b y hy) h
  exact installed_short a z (L.chart _ (a.I.principal L) b y hy h (a.P.recall (.inr z))) rfl
    (principal_action a.P a.f L b y hy h (a.I.principal L) (ChartRAM.principal_fits a hn L b y hy))

set_option maxHeartbeats 1600000 in
theorem orbit_short (hn : a.credit ≤ N) (y : Orbit.Job a.R t e hd k) :
    Short a (answerBound t e N) (.inl (.inr y)) := by
  let z : a.X.Job := .inl (.inr y)
  apply installed_short a z (a.I.run z (a.P.recall (.inr z))) rfl
  dsimp only [z,Inputs.run]
  exact orbit_action a.P a.f y (a.I.orbit y) (ChartRAM.orbit_fits a hn y)

end GI.Quartic.Large.Linear.Jobs.Visible.Limits

