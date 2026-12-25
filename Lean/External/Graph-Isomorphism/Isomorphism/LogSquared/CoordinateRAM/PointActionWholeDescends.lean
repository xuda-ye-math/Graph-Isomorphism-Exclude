module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionWholeProjected

@[expose] public section

/-! # Project the computed representative in the requested row -/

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

theorem whole_descends (g : v.D.slotFix (Physical.first v.D z.val))
    (hg : (v.D.movingAut (Physical.first v.D z.val)).rangeRestrict g = representativeRow v i z k)
    (w : Frame.FourthPower.Space v.N.powerBase.K (v.D.movingSpace z.val)) :
    (Native.original v.D v.covers v.main (atRow v i)).projectAt z.val (copyOp v z.val g w) =
      ((Native.original v.D v.covers v.main (atRow v i)).keptAction v.covers v.main (orbits v.D) z).act (wholeRow v i z k)
        ((Native.original v.D v.covers v.main (atRow v i)).projectAt z.val w) := by
  exact Tape.wholeProjected v.D v.covers v.main (atRow v i) z (wholeRow v i z k)
      (copyOp v z.val g) (wholeOperator_eq v i z k g hg) w

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
