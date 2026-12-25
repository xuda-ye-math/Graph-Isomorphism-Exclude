module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionFrameJob

@[expose] public section

/-! # Reduce the moving branch to the two frame tables and the local action -/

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

def PassageInputs : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PermList Γ (fun b => cutRows (y b) (i b)) →
    ∀ g : ∀ b, Tape.Element (ambientBoard (y b) (i b)),
      AmbientView Γ (fun b => ambientBoard (y b) (i b)) g →
    (∀ b, (tensorGrid (y b) (i b) (g b)).m ≠ 0) →
    ∀ x : ∀ b, (tensorGrid (y b) (i b) (g b)).X, SlotKnown Γ y (fun b => gridSlot (y b) (i b) (g b) (x b)) →
    ∀ p : (∀ b, Placed (y b) (i b) (gridSlot (y b) (i b) (g b) (x b))),
    PortReady Γ (fun b => (y b).D.scalarBasis) (fun b => (passage (y b) (i b) (g b) (x b) (p b)).source) ∧
    PortReady Γ (fun b => (y b).D.scalarBasis) (fun b => (passage (y b) (i b) (g b) (x b) (p b)).target) ∧
    StepReady Γ (fun b => (y b).D.scalarBasis) (fun b => passage (y b) (i b) (g b) (x b) (p b))

theorem readMoving (p : PassageInputs) : MovingRead chosenScale := by
  intro α Γ y h i hi cut g hg
  dsimp only
  intro hn x hx q r hr s hs
  obtain ⟨w,u,t⟩ := p y h i hi cut g hg hn x hx q
  with_reducible_and_instances
    have m := readPassage (Γ := Γ) (d := fun b => (y b).D.scalarBasis) (fun b => passage (y b) (i b) (g b) (x b) (q b))
      (h.data.scalarBasis (fun b => (y b).D)) w u t r hr s hs
  unfold TensorPlay.Scalar at m
  with_reducible_and_instances refine Word.congr m fun b => ?_
  exact congrArg (GI.RAM.Quartic.Elimination.row (Coordinates.fromBasis (y b).D.scalarBasis).tests)
    (passage_value (y b) (i b) (g b) (x b) (q b) (r b) (s b))

theorem fromPassage (p : PassageInputs) (q : SolverInputs) : JobTape.ReadsObserved :=
  fromMoving chosenScale (readMoving p) q

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
