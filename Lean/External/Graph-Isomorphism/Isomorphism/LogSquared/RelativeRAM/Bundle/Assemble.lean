module

public import Isomorphism.LogSquared.RelativeRAM.Bundle.Geometry

@[expose] public section

/-! # All layer data from the row and factor actions -/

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
variable {v : α → Diagram}
namespace Raw
variable (h : Raw Γ v)
include h

theorem layer (j : ∀ i, Fin (v i).k) (hj : Num Γ (fun i => (j i).val)) :
    RelativeCosetPlay.LayerInfo Γ v j := by
  refine ⟨h.geometry j hj,?_⟩
  intro β Δ e inc a ha
  exact h.gens inc (fun i => RelativeCosetPlay.Input.slot (v (e i)) (j (e i)) (a i))
    ((h.pull inc).marked (fun i => j (e i)) (hj.weaken inc) a ha)

theorem diagram_data : RelativeCosetPlay.DiagramData Γ v := by
  refine ⟨h.factors.degree,(h.nodes (Num.const _ 0)).count,h.bottom,?_⟩
  intro β Δ e inc j hj
  exact (h.pull inc).layer j hj

end Raw

variable {main : GI.CFSG}

theorem diagrams (h : RelativeCosetPlay.Build main Raw) : RelativeCosetPlay.Build main RelativeCosetPlay.DiagramData := by
  intro α Γ p y a b c d
  exact (h a b c d).diagram_data

theorem cells (r : Rates) (d : RelativeCosetPlay.Build main Raw)
    (t : RelativeCosetPlay.Build main RelativeCosetPlay.Refinements) : CellRuns main r :=
  RelativeCosetPlay.cells r (diagrams d) t

end GI.LogSquared.Wide.Wire.RelativeBundlePlay
end
