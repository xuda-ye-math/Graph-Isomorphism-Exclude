module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionRowAddress
public import Isomorphism.LogSquared.CoordinateRAM.PointActionSourceRead

@[expose] public section

/-! # Evaluate source and target indices in the same list order -/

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
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open PointBoard.RosterRead
variable (y : ChiefJob) (i : Index y)

variable (g : Tape.Element (ambientBoard y i))
abbrev gridSlot (x : (tensorGrid y i g).X) : Slot y := x

theorem slot_index (x : (tensorGrid y i g).X) :
    ((tensorGrid y i g).hl.orderEquiv.symm x).val =
    ((slotOrder_spec y).orderEquiv.symm (gridSlot y i g x)).val := rfl

theorem source_index (x : (tensorGrid y i g).X) :
    ((tensorGrid y i g).hl.orderEquiv.symm
      ((tensorGrid y i g).M.π (tensorGrid y i g).g x)).val =
    ((slotOrder_spec y).orderEquiv.symm (sourceAt y i g (gridSlot y i g x))).val := by
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  have w := Tape.row_address y.D y.covers y.main (atRow y i) (slots y) (slotOrder_spec y)
  revert g
  dsimp only [tensorGrid,sourceAt,gridSlot,id,ambientBoard]
  with_reducible_and_instances exact w

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
