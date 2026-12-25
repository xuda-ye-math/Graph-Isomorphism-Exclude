module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionGridDigit

@[expose] public section

/-! # Reduce retained entries to a readable action in the old basis -/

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
open GI.RAM.Quartic.Elimination

def LargeRead : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PermList Γ (fun b => cutRows (y b) (i b)) →
    ∀ g : ∀ b, Tape.Element (ambientBoard (y b) (i b)),
      AmbientView Γ (fun b => ambientBoard (y b) (i b)) g →
    ∀ j : ∀ b, LargeSlot (y b) (i b),
    Spectral.At Γ (fun b => (y b).D.activeRows) (fun b => (j b).val) →
    ∀ r : ∀ b, Fin (LargeWidth (y b) (i b) (j b)), Num Γ (fun b => (r b).val) →
    ∀ s : ∀ b, Fin (LargeWidth (y b) (i b) (j b)), Num Γ (fun b => (s b).val) →
    Word Γ (fun b => row (Coordinates.fromBasis (y b).D.scalarBasis).tests
      (largeValue (y b) (i b) (g b) (j b) (r b) (s b)))

theorem retainedEntries (L : LargeRead) : CellRead Retained := by
  intro α Γ y h i hi cut g hg _ _ x hx hp r hr s hs
  have t := fun b => gridDigit (y b) (i b) (g b) (x b) (hp b) (r b) (s b)
  choose j hj using t
  choose u v e using fun b => (hj b).2
  have ha := activeFromSlot (Γ := Γ) (y := y) (fun b => (j b).val)
    (Num.congr hx fun b => congrArg (fun a => ((slotOrder_spec (y b)).orderEquiv.symm a).val)
      (hj b).1.symm)
  apply (L y h i hi cut g hg j ha u (Num.congr hr fun b => (e b).1.symm)
    v (Num.congr hs fun b => (e b).2.1.symm)).congr
  intro b
  exact congrArg (row (Coordinates.fromBasis (y b).D.scalarBasis).tests) (e b).2.2.symm

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
