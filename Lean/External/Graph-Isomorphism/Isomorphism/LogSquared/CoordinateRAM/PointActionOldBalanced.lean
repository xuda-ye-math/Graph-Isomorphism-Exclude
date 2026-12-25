module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionOldFactor

@[expose] public section

/-! # Measure the compressed fourth-power projector in the local tensor basis -/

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


variable (a : ∀ b, (y b).D.activeSlots)
    (ha : Spectral.At Γ (fun b => (y b).D.activeRows) a)


include h hi ha in
theorem oldBalanced (hl : ∀ b, compress (y b).D (a b)) :
    OldTape.Table Γ (fun b => (y b).D.scalarBasis)
      (fun b => SlotFrame.tensorBasis (y b).D (a b))
      (fun b => Physical.retainedBlock (y b).D (y b).covers (y b).main (i b) (a b) (hl b)) := by
  have v := h.data.scalarBasis (fun b => (y b).D)
  have d := slotDim (layers h) a ha
  have f := oldFactor h i hi a ha hl
  exact OldTape.squareTable v (d.mul d) (OldTape.squareTable v d (f 0) (f 1))
    (OldTape.squareTable v d (f 2) (f 3))

include h ha in
theorem oldLength :
    Num Γ (fun b => (List.finRange (SlotFrame.extent (y b).D (a b))).length) := by
  have d := slotDim (layers h) a ha
  exact ((d.mul d).mul (d.mul d)).congr fun _ => List.length_finRange.symm

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
