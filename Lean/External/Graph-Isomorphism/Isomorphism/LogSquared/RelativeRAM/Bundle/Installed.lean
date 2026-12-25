module

public import Isomorphism.LogSquared.RelativeRAM.Bundle.Active

@[expose] public section

/-! # Discharging diagram access for the actual nonalternating branch -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeBundlePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.RelativeFactorPlay
open GI.Graph.FirstPlans.Frame.Layers (legend parentData header parent_header alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open GI.RAM.First.Quartic
open GI.LogSquared.Wide.Wire.RelativePowerPlay
open GI.RAM.First.Affine.Chart.Letters
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.Flags
theorem active (main : GI.CFSG) : RelativeCosetPlay.Build main Raw := by
  intro α Γ p y h _ _ ha
  refine ⟨row_action h,factor_action h,?_⟩
  intro β Δ e inc j hj
  have s := h.pull inc
  exact conjugate_list s (fun i => Family.old (p (e i)) (y (e i)) (j i)) (former s j hj)

theorem installed (main : GI.CFSG) : RelativeCosetPlay.Build main RelativeCosetPlay.DiagramData :=
  diagrams (active main)

theorem cell_runs {main : GI.CFSG} (r : Rates) (t : RelativeCosetPlay.Build main RelativeCosetPlay.Refinements) :
    CellRuns main r :=
  RelativeCosetPlay.cells r (installed main) t

end GI.LogSquared.Wide.Wire.RelativeBundlePlay
end
