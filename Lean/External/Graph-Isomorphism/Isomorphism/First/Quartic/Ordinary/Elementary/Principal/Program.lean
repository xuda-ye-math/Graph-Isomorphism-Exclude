module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Enumeration.Table.Computes
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Compiled
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.InstalledWire

@[expose] public section

/-!
# The installed linear branch with one routine and its actual schedule
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype


open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Enumeration

theorem principal_program (t₀ : Raised.Plan) {ρ : Tables.Rates}
    (T : ∀ d, 5 ≤ d → Tables.Reduction ρ d) (good : TableRAM.EnumerationComputes T Timing.work)
    (layer : Routine) (m : ℕ) : Provides t₀ T layer m PrincipalAt := by
  obtain ⟨r,run⟩ := Session.complete t₀ good layer m
  refine ⟨r,?_⟩
  intro d e k hd t U a y c N rate actual hc res bill x q h ha v hv hs
  subst layer
  let z := Installed.origin a y x q h ha v hv hs
  let u : Session T := ⟨z,Installed.channels a y x q h ha v hv hs,res.valid,rate,actual⟩
  exact Session.required z m c N r (run u N res bill)

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
