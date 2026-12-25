module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Enumeration.Table.Computes
public import GIReduce.Bound.Enumeration.Ordinary.Model
public import GITheory.FPT.Classification
public import GITheory.FPT.Estimates
public import Isomorphism.Quartic.Model.Reduced.Billing
public import Isomorphism.Quartic.Model.Reduced.Independent
public import Isomorphism.First.Quartic.Ordinary.Elementary.Install
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Program.Installed
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Dispatch

@[expose] public section

/-!
# Installing the active controller with its actual table family

The three routines are chosen before any degree or invocation. The
limited occurrence hypotheses are recovered from the common layer
program and the degree-independent billing theorem. In particular
the nonprincipal routine introduces no additional execution premise.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Model.Reduced.Installed

open GI.RAM GI.Faithful.Ordinary GI.Quartic.OrdinaryRAM
open GI.Quartic.Large.Linear
open GI.Quartic.Model.Installed (layer)
open GI.Quartic.OrdinaryRAM.Regular GI.Quartic.OrdinaryRAM.Regular.ElementaryControl

variable (main : GI.CFSG.Factors)

abbrev activeTables (d : ℕ) (hd : 5 ≤ d) : Tables.Reduction
    (Matching.rates base.rates Frame.Enumeration.Model.exponent) d :=
  Matching.tables base.rates hd main.aut

abbrev ActiveArm :=
  Provides (billing base 0 0) (activeTables main) (layerRoutine main) GI.Enumeration.Table.reserve

private def localController (v : Routine) : Controller :=
  ⟨layerRoutine main, fun _ => v⟩

theorem active_of_arms (top : ActiveArm main ExternalAt) (linear : ActiveArm main PrincipalAt)
    (orbit : ActiveArm main OrbitAt) : ActiveRoutineExists main := by
  obtain ⟨e,he⟩ := top
  obtain ⟨p,hp⟩ := linear
  obtain ⟨o,ho⟩ := orbit
  let C : ElementaryControl.Engine := ⟨e,p,o⟩
  let c := localController main C.routine
  refine ⟨C.routine,?_⟩
  intro d hd a N hN y hy
  have hl : (a.site y).VisibleLayers GI.Enumeration.Table.reserve visibleFormat c N :=
    Classical.choose_spec (layer base main 0 GI.Enumeration.Table.reserve) d hd a N hN y hy c rfl
  have res := a.activeResources y hN hy hl
  have bill := installed_charge main a y (layerRoutine main) hN hy
  have spec : ElementaryControl.Services (a.site y) GI.Enumeration.Table.reserve c N C :=
    ⟨he a y (c := c) (N := N) rfl HEq.rfl rfl res bill,
      hp a y (c := c) (N := N) rfl HEq.rfl rfl res bill,
      ho a y (c := c) (N := N) rfl HEq.rfl rfl res bill⟩
  have h := ElementaryControl.Services.equations spec (Nat.le_trans (by decide : 1 ≤ 2) res.cap.two) rfl
  exact ⟨h.direct,h.copy⟩

theorem active_of_tables (good : TableRAM.EnumerationComputes (activeTables main) Timing.work)
    (top : ActiveArm main ExternalAt) (linear : ActiveArm main PrincipalAt) :
    ActiveRoutineExists main :=
  active_of_arms main top linear
    (Perfect.orbit_program (billing base 0 0) (activeTables main) good
      (layerRoutine main) GI.Enumeration.Table.reserve)

end GI.Quartic.Model.Reduced.Installed
