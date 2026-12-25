module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionGridSources

@[expose] public section

/-! # Reduce motion to the coefficients of the individual slot actions -/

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

def LocalQueries : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ r : ∀ i, Index (y i), Num Γ (fun i => (r i).val) →
    PermList Γ (fun i => cutRows (y i) (r i)) →
    ∀ g : ∀ i, Tape.Element (ambientBoard (y i) (r i)),
      AmbientView Γ (fun i => ambientBoard (y i) (r i)) g →
    (∀ i, (tensorGrid (y i) (r i) (g i)).m ≠ 0) →
    let z := fun i => tensorGrid (y i) (r i) (g i)
    TensorEntry.Local (fun i => (z i).active) (fun i => (z i).hl)
      (fun i => (z i).M) (fun i => (z i).g) Γ (fun i => (y i).D.scalarBasis)

theorem withSources (t : LocalQueries) : MotionQueries := by
  intro α Γ y h r hr cut g hg hn
  exact ⟨gridSources h r hr g hg, t y h r hr cut g hg hn⟩

theorem renderLocal (t : LocalQueries) (q : SolverInputs) : JobTape.ReadsObserved :=
  renderMoving (withSources t) q

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
