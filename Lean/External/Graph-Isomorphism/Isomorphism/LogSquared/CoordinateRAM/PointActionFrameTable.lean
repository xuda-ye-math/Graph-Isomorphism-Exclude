module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionFrameTravel

@[expose] public section

/-! # Read the conjugation table at every moving position -/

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
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))
    (cut : PermList Γ (fun b => cutRows (y b) (i b)))
    (g : ∀ b, Tape.Element (ambientBoard (y b) (i b)))
    (x : ∀ b, (tensorGrid (y b) (i b) (g b)).X)
    (hx : SlotKnown Γ y (fun b => gridSlot (y b) (i b) (g b) (x b)))
    (p : ∀ b, Placed (y b) (i b) (gridSlot (y b) (i b) (g b) (x b)))
variable (hn : ∀ b, (tensorGrid (y b) (i b) (g b)).m ≠ 0)

include h hi cut hx hn in
theorem frameConjugation :
    Conjugation (fun b => (passage (y b) (i b) (g b) (x b) (p b)).target.slot)
      (fun b => (passage (y b) (i b) (g b) (x b) (p b)).target.rep)
      (fun b => (passage (y b) (i b) (g b) (x b) (p b)).target.frame)
      Γ (fun b => (y b).D.scalarBasis) := by
  obtain ⟨hy,ht⟩ := nativeTravel h i hi cut g x hx p
  have h0 : TensorEntry.Address (fun b => (tensorGrid (y b) (i b) (g b)).hl) Γ x :=
    Num.congr hx fun b => (slot_index (y b) (i b) (g b) (x b)).symm
  have r := SampleChart.measureBoth h i hi g (fun b => routeElement (y b) (i b) (g b) (x b) (p b)) ht
  intro β Δ u inc
  exact TensorEntry.portTable (fun b => tensorGrid (y b) (i b) (g b))
      (fun b => SampleChart.genuine (y b) (i b) (routeElement (y b) (i b) (g b) (x b) (p b)))
      hn r x (fun b => routeTarget (y b) (i b) (g b) (x b) (p b)) h0 hy
      (fun b => (passage (y b) (i b) (g b) (x b) (p b)).target) (fun b => jobRealizes (y b) (i b) (g b) (x b) (p b)) inc

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
