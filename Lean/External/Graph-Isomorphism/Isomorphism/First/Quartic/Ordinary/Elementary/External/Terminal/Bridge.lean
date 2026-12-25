module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Enumeration.Table.Computes
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Principal
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Install

@[expose] public section

/-!
# The outer routine from the two remaining local computations
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open Layers

open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.Completion
open GI.Faithful.Ordinary.TopPrincipal
open scoped IsMulCommutative GI.Faithful.Layer.Slice


open GI.RAM.First.Quartic.Inflation.Affine.Terminal

open GI.Faithful.Ordinary.Frame
open Affine.ChiefScan

theorem top_of_render (t₀ : Raised.Plan) {ρ : Tables.Rates}
    (T : ∀ d, 5 ≤ d → Tables.Reduction ρ d) (good : TableRAM.EnumerationComputes T Timing.work)
    (refines : Refines) (render : RendersAt) (layer : Routine) (m : ℕ) :
    Provides t₀ T layer m ExternalAt :=
  top_from t₀ T good (principal_of_render good refines render) layer m


end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External
