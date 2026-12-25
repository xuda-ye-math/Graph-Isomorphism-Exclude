module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionFrameCoherent

@[expose] public section

/-! # One frame reader handles both ends of the local action -/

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

def FrameInputs : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PermList Γ (fun b => cutRows (y b) (i b)) →
    ∀ g : ∀ b, Tape.Element (ambientBoard (y b) (i b)),
      AmbientView Γ (fun b => ambientBoard (y b) (i b)) g →
    (∀ b, (tensorGrid (y b) (i b) (g b)).m ≠ 0) →
    ∀ x : ∀ b, (tensorGrid (y b) (i b) (g b)).X, SlotKnown Γ y (fun b => gridSlot (y b) (i b) (g b) (x b)) →
    ∀ p : (∀ b, Placed (y b) (i b) (gridSlot (y b) (i b) (g b) (x b))),
    PortReady Γ (fun b => (y b).D.scalarBasis) (fun b => (passage (y b) (i b) (g b) (x b) (p b)).target) ∧
    StepReady Γ (fun b => (y b).D.scalarBasis) (fun b => passage (y b) (i b) (g b) (x b) (p b))

theorem bothFrames (p : FrameInputs) : PassageInputs := by
  intro α Γ y h i hi cut g hg hn x hx q
  refine ⟨?_,p y h i hi cut g hg hn x hx q⟩
  have hx' := knownOrigin h i hi g hg x hx
  choose u hu using fun b => coherentPaths (y b) (i b) (g b) (x b) (q b)
  have w := (p y h i hi cut g hg hn
    (fun b => (tensorGrid (y b) (i b) (g b)).origin (x b)) hx' u).1
  with_reducible_and_instances
    exact (congrArg (PortReady Γ (fun b => (y b).D.scalarBasis)) (funext hu)).mpr w

theorem fromFrames (p : FrameInputs) (q : SolverInputs) : JobTape.ReadsObserved :=
  fromPassage (bothFrames p) q

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
