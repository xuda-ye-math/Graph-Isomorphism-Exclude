module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionLayout

@[expose] public section

/-! # Specialize the product grid to the row actually selected by the job -/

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

variable (y : ChiefJob) (r : Index y)

def tensorGrid : Tape.Element (ambientBoard y r) → TensorEntry.Grid y.N.powerBase.K := by
  unfold ambientBoard
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  with_reducible_and_instances exact Tape.rowGrid y.D y.covers y.main (atRow y r) (slots y) (slotOrder_spec y)

theorem grid_length (g : Tape.Element (ambientBoard y r)) :
    (tensorGrid y r g).l.length = (slotOrder y).length := rfl

theorem grid_rank (g : Tape.Element (ambientBoard y r)) :
    (tensorGrid y r g).m = Module.finrank y.N.powerBase.K (rowSpace y r) := rfl

theorem grid_act (g : Tape.Element (ambientBoard y r)) (v : rowSpace y r) :
    ambientOperator y r g v = (tensorGrid y r g).act v := by
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  rw [operator_eq]
  have he := Tape.rowGrid_eval y.D y.covers y.main (atRow y r) (slots y) (slotOrder_spec y)
  suffices h : ∀ (u : Tape.Element (ambientBoard y r)) (w : rowSpace y r),
      actual y r u w = (tensorGrid y r u).act w from h g v
  dsimp only [actual,tensorGrid,id,ambientBoard,rowSpace,family]
  with_reducible_and_instances exact he

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
