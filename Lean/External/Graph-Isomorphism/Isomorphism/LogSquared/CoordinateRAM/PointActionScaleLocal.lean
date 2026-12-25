module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionGridSources
public import Isomorphism.LogSquared.CoordinateRAM.PointActionScaleQueries

@[expose] public section

/-! # Retain all stationary queries and normalize only local matrices -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical


open GI.FiniteAlgebra GI.Vector.Affine PointBoard
open GI.FiniteAlgebra.ExtensionRows
open scoped TensorProduct
namespace JobTape

def ScaledLocal (a : Scale) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ r : ∀ i, Index (y i), Num Γ (fun i => (r i).val) →
    PermList Γ (fun i => cutRows (y i) (r i)) →
    ∀ g : ∀ i, Tape.Element (ambientBoard (y i) (r i)),
      AmbientView Γ (fun i => ambientBoard (y i) (r i)) g →
    (∀ i, (tensorGrid (y i) (r i) (g i)).m ≠ 0) →
    let z := fun i => tensorGrid (y i) (r i) (g i)
    TensorEntry.Local (fun i => (z i).active) (fun i => (z i).hl)
      (fun i => ((z i).rescale (a (y i) (r i) (g i))).M) (fun i => (z i).g) Γ (fun i => (y i).D.scalarBasis)

theorem scaledLocalQueries (a : Scale) (p : ScaledLocal a) : ScaledQueries a := by
  intro α Γ y h i hi cut g hg hn
  exact ⟨SampleChart.gridWidths h i hi SampleChart.readOldWidths g,
    SampleChart.nativePairs h i hi (SampleChart.selectUnits SampleChart.readOldUnits) g,
    gridSources h i hi g hg,p y h i hi cut g hg hn⟩

theorem renderScaledLocal (a : Scale) (p : ScaledLocal a) (q : SolverInputs) :
    JobTape.ReadsObserved :=
  renderRescaled a (scaledLocalQueries a p) q

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
