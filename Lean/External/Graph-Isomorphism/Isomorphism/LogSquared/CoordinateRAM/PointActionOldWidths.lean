module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionOldChart
public import Isomorphism.LogSquared.CoordinateRAM.PointActionMotionQueries

@[expose] public section

/-! # Discharge the old-width query and read the lift in its displayed basis -/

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



theorem readOldWidths : ReadsOldWidths := by
  intro α Γ y h i hi a ha _
  exact oldSize h i hi a ha

variable (a : ∀ b, (y b).D.activeSlots)
    (ha : Spectral.At Γ (fun b => (y b).D.activeRows) a)


include h hi ha in
theorem localUnits (j k : ∀ b, Fin (LocalWidth (y b) (i b) (a b)))
    (hj : Num Γ (fun b => (j b).val)) (hk : Num Γ (fun b => (k b).val)) :
    ∃ A : ∀ b, Physical.ActiveEnd (y b).D (a b),
      (∀ b, LiftsUnit (y b) (i b) (a b) (j b) (k b) (A b)) ∧
      OldTape.Table Γ (fun b => (y b).D.scalarBasis)
        (fun b => SlotFrame.tensorBasis (y b).D (a b)) A := by
  refine ⟨fun b => OldTape.liftUnit (localColumns (y b) (i b) (a b)) (j b) (k b),?_,
    oldTable h i hi a ha j k hj hk⟩
  exact fun b => OldTape.lift_apply (localColumns (y b) (i b) (a b)) (j b) (k b)

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
