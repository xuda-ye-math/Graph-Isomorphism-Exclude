module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepReindex
public import Isomorphism.LogSquared.CoordinateRAM.PointActionWholeStep

@[expose] public section

/-! # Read the whole operator with the native address -/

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

theorem whole_index (g : v.D.slotFix (Physical.first v.D z.val))
    (hg : (v.D.movingAut (Physical.first v.D z.val)).rangeRestrict g = representativeRow v i z k) :
    Descends v i (baseSlot v i (.inr z)) (alignEnd v _ z.val
      (Tape.whole_eq v.D v.covers v.main (atRow v i) z) (copyOp v z.val g)) (actionAt v i (.inr z) k) := by
  exact whole_step v i z k g hg

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
