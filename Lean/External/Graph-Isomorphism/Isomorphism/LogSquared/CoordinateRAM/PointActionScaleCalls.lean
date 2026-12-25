module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionCalls
public import Isomorphism.LogSquared.CoordinateRAM.PointActionRescaled

@[expose] public section

/-! # Use normalized local entries when only the total operator is canonical -/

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
def ScaledInputs : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ r : ∀ i, Index (y i), Num Γ (fun i => (r i).val) →
    PermList Γ (fun i => cutRows (y i) (r i)) →
    ∀ g : ∀ i, Tape.Element (ambientBoard (y i) (r i)),
      AmbientView Γ (fun i => ambientBoard (y i) (r i)) g →
    let z := fun i => tensorGrid (y i) (r i) (g i)
    ∃ a : ∀ i, (z i).X → (y i).N.powerBase.Kˣ,
      TensorEntry.Inputs (fun i => (z i).rescale (a i)) Γ (fun i => (y i).D.scalarBasis)

theorem tensor_scaled (p : ScaledInputs) : ReadsTensor := by
  intro α Γ y h r hr cut g hg v hv
  let z := fun i => tensorGrid (y i) (r i) (g i)
  have hm : Num Γ (fun i => (z i).m) := (SampleChart.dimension h r hr).congr
    fun i => (grid_rank (y i) (r i) (g i)).symm
  have hs : Num Γ (fun i => (z i).l.length) := (slotLength h).congr
    fun i => (grid_length (y i) (r i) (g i)).symm
  obtain ⟨a,ha⟩ := p y h r hr cut g hg
  have hw := TensorEntry.useScaled z (h.data.scalarBasis (fun i => (y i).D)) hm hs
    a ha v (hv.congr fun i => grid_input (y i) (r i) (g i) (v i))
  exact hw.congr fun i => (grid_output (y i) (r i) (g i) (v i)).symm

theorem renderScaled (p : ScaledInputs) (q : SolverInputs) : JobTape.ReadsObserved :=
  renderTensor (tensor_scaled p) q

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
