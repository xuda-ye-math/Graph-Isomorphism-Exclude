module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionScaleQueries
public import Isomorphism.LogSquared.CoordinateRAM.PointActionGridCell

@[expose] public section

/-! # A stationary source has precisely the same coefficient after scaling -/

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

variable (y : ChiefJob) (i : Index y) (g : Tape.Element (ambientBoard y i))

theorem fixedOrigin (x : (tensorGrid y i g).X)
    (hx : ¬ MovesHere y i (gridSlot y i g x)) :
    (tensorGrid y i g).origin x = x := by
  apply (tensorGrid y i g).hl.orderEquiv.symm.injective
  apply Fin.ext
  exact (source_index y i g x).trans
    ((congrArg (fun v => ((slotOrder_spec y).orderEquiv.symm v).val)
      (sourceFixed y i g _ hx)).trans (slot_index y i g x).symm)

theorem stationaryScale (a : Scale) (x : (tensorGrid y i g).X)
    (hx : ¬ MovesHere y i (gridSlot y i g x)) :
    let z := tensorGrid y i g
    ∀ r : Fin (z.width x), ∀ s : Fin (z.width (z.origin x)),
      (z.rescale (a y i g)).value x r s = z.value x r s := by
  intro z r s
  have e := FrameScale.local_entry z.M (a y i g) z.active z.g x r s
  rw [FrameScale.idle z.M _ z.g x (fixedOrigin y i g x hx),Units.val_one,one_mul] at e
  exact e

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
