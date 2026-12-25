module

public import Isomorphism.LogSquared.RelativeRAM.Coset.Requirements

@[expose] public section

/-! # Install all factor cells given static diagrams and only the large refinements -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCosetPlay
open GI.LogSquared.Wide.Wire.CosetPlay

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

def Build (main : GI.CFSG) (P : {α : Type} → Formula.Context α → (α → Diagram) → Prop) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} {p : α → Problem} {y : ∀ i, RelativeFactorPlay.Request (p i)},
    RelativeFactorPlay.Data Γ p y →
    (∀ i, 1 < (y i).degree) →
    (∀ i, Tables.Fixed.Factor.ShortPower (y i).B (y i).U (p i).x.X.N) →
    ∀ ha : ∀ i, ¬ Work.letters (p i) (y i),
    P Γ (fun i => diagram (p i) (y i) main (ha i))

variable {main : GI.CFSG}

theorem base (main : GI.CFSG) : Build main Static := by
  intro α Γ p y h _ _ ha
  have k := h.origin.coords
  have coord : Coordinates Γ (fun i => Work.inner (p i) (y i)) := ⟨k.head⟩
  exact ⟨h.origin.wire,coord,h.degree,h.origin.scale,h.origin.width,
    fun i => real (p i) (y i) main (ha i)⟩

theorem catalogue_of_build (d : Build main DiagramData) (r : Build main Refinements) :
    ReadCatalogue main := by
  intro α Γ p y h a s ha
  exact indexed main (base main h a s ha) (d h a s ha) (r h a s ha)

theorem cells (r : Rates) (diagrams : Build main DiagramData) (trees : Build main Refinements) :
    CellRuns main r :=
  RelativePowerPlay.cells r (catalogue_of_build diagrams trees)

end GI.LogSquared.Wide.Wire.RelativeCosetPlay
end
