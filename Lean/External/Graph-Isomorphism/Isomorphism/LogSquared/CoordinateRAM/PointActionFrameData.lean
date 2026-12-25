module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionFrameWidth

@[expose] public section

/-! # Read the representative width from the grid without a second search -/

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

open FramePlay

def MatrixInputs : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PermList Γ (fun b => cutRows (y b) (i b)) →
    ∀ g : ∀ b, Tape.Element (ambientBoard (y b) (i b)),
      AmbientView Γ (fun b => ambientBoard (y b) (i b)) g →
    (∀ b, (tensorGrid (y b) (i b) (g b)).m ≠ 0) →
    ∀ x : ∀ b, (tensorGrid (y b) (i b) (g b)).X, SlotKnown Γ y (fun b => gridSlot (y b) (i b) (g b) (x b)) →
    ∀ p : (∀ b, Placed (y b) (i b) (gridSlot (y b) (i b) (g b) (x b))),
    Conjugation (fun b => (passage (y b) (i b) (g b) (x b) (p b)).target.slot)
      (fun b => (passage (y b) (i b) (g b) (x b) (p b)).target.rep)
      (fun b => (passage (y b) (i b) (g b) (x b) (p b)).target.frame)
      Γ (fun b => (y b).D.scalarBasis) ∧
    StepReady Γ (fun b => (y b).D.scalarBasis) (fun b => passage (y b) (i b) (g b) (x b) (p b))

theorem includeWidths (e : MatrixInputs) : FrameInputs := by
  intro α Γ y h i hi cut g hg hn x hx p
  obtain ⟨u,v⟩ := e y h i hi cut g hg hn x hx p
  unfold PortReady
  with_reducible_and_instances refine ⟨⟨?_,u⟩,v⟩
  have t : TensorEntry.Address (fun b => (tensorGrid (y b) (i b) (g b)).hl) Γ x :=
    Num.congr hx fun b => (slot_index (y b) (i b) (g b) (x b)).symm
  with_reducible_and_instances
    exact namedWidth (fun b => tensorGrid (y b) (i b) (g b))
      (SampleChart.gridWidths h i hi SampleChart.readOldWidths g) x t
      (fun b => (passage (y b) (i b) (g b) (x b) (p b)).target)

theorem fromMatrices (p : MatrixInputs) (q : SolverInputs) : JobTape.ReadsObserved :=
  fromFrames (includeWidths p) q

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
