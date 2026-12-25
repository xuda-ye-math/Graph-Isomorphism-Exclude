module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionFrameRowFamily
public import Isomorphism.LogSquared.CoordinateRAM.PointActionFramePassage
public import Isomorphism.LogSquared.CoordinateRAM.PointActionMarkClose

@[expose] public section

/-! # Choose the representative scale and passage on the native board -/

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
variable (y : ChiefJob) (i : Index y) (g : Tape.Element (ambientBoard y i))
    (x : (tensorGrid y i g).X)

def paths : FramePlay.Family (tensorGrid y i)
    (fun u w => Placed y i (gridSlot y i u w)) := by
  delta gridSlot Placed MovesHere tensorGrid ambientBoard id
  with_reducible_and_instances
    exact @Tape.rowFamily _ _ _ _ _ _ y.D _ _ y.covers y.main (atRow y i)
      (Fintype.ofFinite _) _ (slots y) _ (slotOrder_spec y)

def chosenScale : Scale := fun u j => (paths u j).scale

abbrev passage := (paths y i).atSlot

theorem passage_value (h : Placed y i (gridSlot y i g x)) :
    let z := tensorGrid y i g
    ∀ (r : Fin (z.width x)) (s : Fin (z.width (z.origin x))),
      (passage y i g x h).entry r s = (z.rescale (chosenScale y i g)).value x r s :=
  (paths y i).value g x h

end JobTape
end GI.LogSquared.Wide.Wire.CoordinatePlay
end
