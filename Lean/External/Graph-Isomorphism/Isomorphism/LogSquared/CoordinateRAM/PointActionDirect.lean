module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionForm

@[expose] public section

/-! # Expose the scheduled operator in the native row without any transport of group elements -/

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

def directPacket (y : ChiefJob) (r : Index y) : StackRead.Packet :=
  ⟨ambientBoard y r,rowSpace y r,restrictedSample y r,ambientOperator y r⟩

theorem directPacket_eq (y : ChiefJob) (r : Index y) : nativePacket y r = directPacket y r := by
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  apply (Tape.packet_form y.D y.covers y.main (atRow y r) (slots y)).trans
  dsimp only [Tape.directPacket,directPacket,ambientBoard,ambientOperator,restrictedSample,
    rowSpace,family,SampleChart.nativeBasis,id]

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
