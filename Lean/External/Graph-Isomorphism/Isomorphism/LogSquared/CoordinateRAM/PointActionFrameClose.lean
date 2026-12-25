module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionFrameTable

@[expose] public section

/-! # Reduce the moving cells to local actions in the representative bases -/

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

def StepInputs : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PermList Γ (fun b => cutRows (y b) (i b)) →
    ∀ g : ∀ b, Tape.Element (ambientBoard (y b) (i b)),
      AmbientView Γ (fun b => ambientBoard (y b) (i b)) g →
    (∀ b, (tensorGrid (y b) (i b) (g b)).m ≠ 0) →
    ∀ x : ∀ b, (tensorGrid (y b) (i b) (g b)).X, SlotKnown Γ y (fun b => gridSlot (y b) (i b) (g b) (x b)) →
    ∀ p : (∀ b, Placed (y b) (i b) (gridSlot (y b) (i b) (g b) (x b))),
    StepReady Γ (fun b => (y b).D.scalarBasis) (fun b => passage (y b) (i b) (g b) (x b) (p b))

theorem includeConjugation (e : StepInputs) : MatrixInputs := by
  unfold StepInputs at e
  intro α Γ y h i hi cut g hg hn x hx p
  with_reducible_and_instances refine ⟨?_,?_⟩
  · intro β Δ u inc
    exact frameConjugation h i hi cut g x hx p hn inc
  · with_reducible_and_instances exact e y h i hi cut g hg hn x hx p

theorem fromSteps (p : StepInputs) (q : SolverInputs) : JobTape.ReadsObserved :=
  fromMatrices (includeConjugation p) q

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
