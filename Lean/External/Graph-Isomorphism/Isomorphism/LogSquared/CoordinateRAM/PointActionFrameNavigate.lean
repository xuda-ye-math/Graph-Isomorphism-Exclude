module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionFrameMeasured
public import Isomorphism.LogSquared.CoordinateRAM.PointBranchScan

@[expose] public section

/-! # Locate the original moving block and follow its saved orbit route -/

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

open PositionTape
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))
    (cut : PermList Γ (fun b => cutRows (y b) (i b)))
    (g : ∀ b, Tape.Element (ambientBoard (y b) (i b)))
    (x : ∀ b, (tensorGrid (y b) (i b) (g b)).X)
    (hx : SlotKnown Γ y (fun b => gridSlot (y b) (i b) (g b) (x b)))
    (p : ∀ b, Placed (y b) (i b) (gridSlot (y b) (i b) (g b) (x b)))

include h hi cut hx in
theorem travelKnown :
    let a := fun b => movableIndex (y b) (i b) (gridSlot (y b) (i b) (g b) (x b)) (p b)
    SlotKnown Γ y (fun b => slotOf (y b) (i b) ((branch (y b) (i b)).representative (a b))) ∧
    Scan.Table Γ (fun b => travel (y b) (i b) (a b)) := by
  intro a
  have ha := (blockNumbers i a).mp ((boardSlot h i hi _ p).mpr hx)
  have u := (selection h i hi).blockList.slot a ha
  obtain ⟨k,ht⟩ := navigation h i hi a u cut
  exact ⟨slotFromBlock h i hi _ ((selection h i hi).blockList.locate _ k),ht⟩

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
