module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Enumeration.Table.Computes
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Promote

@[expose] public section

/-!
# The uniform external routine from a recorded terminal computation
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open Layers

open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Enumeration
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

theorem top_from (t₀ : Raised.Plan) {ρ : Tables.Rates}
    (T : ∀ d, 5 ≤ d → Tables.Reduction ρ d) (good : TableRAM.EnumerationComputes T Timing.work)
    (compute : PrincipalComputation T) (layer : Routine) (m : ℕ) :
    Provides t₀ T layer m ExternalAt := by
  obtain ⟨r,run⟩ := @Cost.PlaysOn.compile.{_,0} _ _ (Replay T (OrbitSolver.domain t₀)) (fun v => v.sample)
    (Replay.plays good compute) m t₀ layer
  refine ⟨r,?_⟩
  intro d e k hd t U a y c N rate actual hc res bill x q h s hs
  subst layer
  let z := Installed.occurrence a y x q h s hs
  obtain ⟨u,hu⟩ := Installed.sample (T := T) a y x q h s hs rate actual _ bill.domain
  have exec := @run u _ z.issued z.ask z.answer
  rw [hu] at exec
  exact exec rfl N (Nat.le_trans (by decide : 1 ≤ 2) res.cap.two) (z.paid res bill)

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External
