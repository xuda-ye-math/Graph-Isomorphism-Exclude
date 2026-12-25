module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepLink

@[expose] public section

/-! # Obtain the representative position and local row from the input -/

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

open PointBoard.RosterRead
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))
    (cut : PermList Γ (fun b => cutRows (y b) (i b)))
    (g : ∀ b, Tape.Element (ambientBoard (y b) (i b)))
    (x : ∀ b, (tensorGrid (y b) (i b) (g b)).X)
    (hx : SlotKnown Γ y (fun b => gridSlot (y b) (i b) (g b) (x b)))
    (p : ∀ b, Placed (y b) (i b) (gridSlot (y b) (i b) (g b) (x b)))

include h hi cut hx in
theorem repAddress :
    Spectral.At Γ (fun b => addresses (y b) (i b))
      (fun b => repAt (y b) (i b) (g b) (x b) (p b)) := by
  apply blockFromSlot h i hi
  have hy := (nativeTravel h i hi cut g x hx p).1
  apply Num.congr hy
  intro b
  with_reducible_and_instances
    exact slot_index (y b) (i b) (g b) (routeTarget (y b) (i b) (g b) (x b) (p b))

include h hi hx in
theorem sourceIndex (hg : AmbientView Γ (fun b => ambientBoard (y b) (i b)) g) :
    let z := fun b => siteOf (y b) (i b) (routeBlock (y b) (i b) (g b) (x b) (p b))
    ∃ j : ∀ b, Fin ((ambientBoard (y b) (i b)).locals (z b)).length,
      Num Γ (fun b => (j b).val) ∧
      ∀ b, (g b).val.base ((g b).val.outer (z b)) =
        (((ambientBoard (y b) (i b)).locals (z b)).get (j b)).val := by
  intro z
  exact hg.read.stepIndex z ((boardSlot h i hi _ p).mpr hx)

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
