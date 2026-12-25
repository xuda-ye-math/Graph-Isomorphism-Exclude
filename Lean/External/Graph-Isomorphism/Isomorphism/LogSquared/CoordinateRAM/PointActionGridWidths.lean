module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionSlotWidths

@[expose] public section

/-! # Transfer the listed widths to every ambient grid -/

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



open JobTape PointBoard

include h hi in
theorem gridWidths (read : ReadsOldWidths)
    (g : ∀ b, Tape.Element (ambientBoard (y b) (i b))) :
    Radix.Entries (Γ := Γ) (fun b => (tensorGrid (y b) (i b) (g b)).width)
      (fun b => (tensorGrid (y b) (i b) (g b)).l) := by
  intro β Δ e inc j hj
  exact slotWidths h i hi read e inc j hj

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
