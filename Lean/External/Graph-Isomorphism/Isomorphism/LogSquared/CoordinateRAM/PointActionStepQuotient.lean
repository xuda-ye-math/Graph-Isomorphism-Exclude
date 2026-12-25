module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepEquiv

@[expose] public section

/-! # Identify a block entry in its active quotient basis -/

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
abbrev cellMap (v : ChiefJob) (j : Index v) (z : Block v j) (m : Fin (cellCount v j z)) :=
  ((Native.original v.D v.covers v.main (atRow v j)).onBlock v.covers v.main (orbits v.D) z).act
    ((Tape.blockListAt v.D v.covers v.main (atRow v j) z).get m)

theorem cell_matches (v : ChiefJob) (j : Index v) (z : Block v j) (m : Fin (cellCount v j z))
    (r s : Fin (cellWidth v j z)) :
    let c := Tape.activeBasis v.D v.covers v.main (atRow v j) (baseSlot v j z)
    c.repr (cellMap v j z m (c s)) r = cellAt v j z m r s := by
  delta cellAt Tape.blockEntry Tape.blockValue baseSlot cellMap
  rfl

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
