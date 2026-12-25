module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionGatherUnits

@[expose] public section

/-! # Descend the digit-indexed product through the actual row quotient -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.LogSquared.Classical.Twist.Data GI.FiniteAlgebra Module
open GI.Vector.Coordinates.Decompose.Effective GI.Vector.Affine
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace SampleChart
open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.FiniteAlgebra.ExtensionRows
open scoped _root_.Classical
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))


open JobTape

variable (j k : ∀ b, DigitVector (y b) (i b))
    (hj : TensorEntry.Digits (w := fun b => Radices (y b) (i b))
      (fun b => slotOrder_spec (y b)) Γ j)
    (hk : TensorEntry.Digits (w := fun b => Radices (y b) (i b))
      (fun b => slotOrder_spec (y b)) Γ k)

include h hi hj hk in
theorem unitCoefficients (read : ReadsUnits) :
    TensorEntry.Coefficients (fun b => nativeBasis (y b) (i b)) Γ
      (fun b => (y b).D.scalarBasis) (fun b => PiTensorProduct.map
        (Tape.unitFamily (y b).D (y b).covers (y b).main (i b) (j b) (k b))) := by
  intro β Δ e inc
  have t := gatherUnits h i hi j k hj hk read
  exact assembledEntries h i hi t.choose _ t.choose_spec.2
    (fun b => Tape.unit_compatible (y b).D (y b).covers (y b).main
      (i b) (j b) (k b) (t.choose b) (t.choose_spec.1 b)) inc

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
