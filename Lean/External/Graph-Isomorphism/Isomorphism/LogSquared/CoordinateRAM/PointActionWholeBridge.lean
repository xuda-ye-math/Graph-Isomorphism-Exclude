module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionWholePrimary
public import Isomorphism.LogSquared.CoordinateRAM.PointActionWholeCopy

@[expose] public section

/-! # Recover the exact operator on a whole block -/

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

open GI.Vector.Coordinates SampleChart
variable (v : ChiefJob) (i : Index v) (z : WholeAt v) (k : Fin (cellCount v i (.inr z)))

abbrev nativeWhole := Tape.wholeOperator v.D v.covers v.main z (wholeRow v i z k)

theorem restrict_action {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (A : Normalized F G V) (U : Subgroup G) (t : U) :
    ((A.comap U.subtype).act t).toLinearMap = (A.act t.val).toLinearMap := rfl

theorem native_copy : (nativeWhole v i z k).toLinearMap =
    Physical.bringBack v.D z.val
      ((SlotFrame.measuredFourth v.D (Physical.first v.D z.val)).act
        (representativeRow v i z k)).toLinearMap := by
  exact (restrict_action (copyModel v.D z.val (orbits v.D))
    (localLimit v.D (orbits v.D) ((orbits v.D).kind z.val)) (wholeRow v i z k)).trans
      (Physical.copy_apply v.D z.val (representativeRow v i z k))

theorem wholeOperator_eq (g : v.D.slotFix (Physical.first v.D z.val))
    (hg : (v.D.movingAut (Physical.first v.D z.val)).rangeRestrict g = representativeRow v i z k) :
    copyOp v z.val g = (nativeWhole v i z k).toLinearMap := by
  exact (congrArg (fun t => Physical.bringBack v.D z.val
    ((SlotFrame.measuredFourth v.D (Physical.first v.D z.val)).act t).toLinearMap) hg).trans
    (native_copy v i z k).symm

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
