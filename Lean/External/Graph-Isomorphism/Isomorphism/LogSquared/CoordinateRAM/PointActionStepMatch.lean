module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepQuotient
public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepScalar

@[expose] public section

/-! # Type the block action in the active quotient -/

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

open SampleChart GI.RAM.Quartic.Elimination
abbrev actionAt (v : ChiefJob) (j : Index v) (z : Block v j) (m : Fin (cellCount v j z)) :
    (frame v j).R.spaceAt (baseSlot v j z) ≃ₗ[v.N.powerBase.K]
      (frame v j).R.spaceAt (baseSlot v j z) :=
  cellMap v j z m


theorem action_matches (v : ChiefJob) (j : Index v) (z : Block v j)
    (m : Fin (cellCount v j z)) (r s : Fin (cellWidth v j z)) :
    let c := Tape.activeBasis v.D v.covers v.main (atRow v j) (baseSlot v j z)
    c.repr (actionAt v j z m (c s)) r = cellAt v j z m r s := by
  delta actionAt
  with_reducible_and_instances exact cell_matches v j z m r s

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
