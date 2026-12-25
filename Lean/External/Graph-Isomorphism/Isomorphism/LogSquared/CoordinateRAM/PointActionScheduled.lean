module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionJob

@[expose] public section

/-! # Identify the exact job packet independently of the two sample vectors -/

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

open StackRead
def nativePacket (y : ChiefJob) (r : Index y) : StackRead.Packet :=
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  Tape.rowPacket y.D y.covers y.main (atRow y r) (slots y)

set_option maxHeartbeats 480000 in
theorem scheduledPacket (y : ChiefJob) (r : Index y) (q : LinePair y r) :
    @StackRead.Setup.packet (delivery y r q).board (schedule y r q).types _
      (schedule y r q).program (stored y r q) (work y r q) (setup y r q) = nativePacket y r := by
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  exact Tape.rowPacket_eq y.D y.covers y.main (atRow y r) (slots y) y.polar (dimension y) q

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
