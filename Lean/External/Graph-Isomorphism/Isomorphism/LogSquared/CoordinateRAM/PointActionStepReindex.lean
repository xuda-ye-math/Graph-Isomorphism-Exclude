module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepAlign

@[expose] public section

/-! # Apply the indexed entry reader after identifying the underlying slot -/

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

open SampleChart GI.RAM.Quartic.Elimination
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))
    (x : ∀ b, Block (y b) (i b))
    (ha : Spectral.At Γ (fun b => (y b).D.activeRows)
      (fun b => baseSlot (y b) (i b) (x b)))
    (k : ∀ b, Fin (cellCount (y b) (i b) (x b)))


variable (a : ∀ b, (y b).D.activeSlots)
    (e : ∀ b, baseSlot (y b) (i b) (x b) = a b)
    (A : ∀ b, Physical.ActiveEnd (y b).D (a b))
    (ht : ActiveTable Γ (y := y) a A)
    (he : ∀ b, Descends (y b) (i b) (baseSlot (y b) (i b) (x b)) (alignEnd (y b) _ _ (e b) (A b))
      (actionAt (y b) (i b) (x b) (k b)))

set_option maxHeartbeats 950000 in
include h hi ha ht he in
theorem cellByIndex (r s : ∀ b, Fin (cellWidth (y b) (i b) (x b)))
    (hr : Num Γ (fun b => (r b).val)) (hs : Num Γ (fun b => (s b).val)) :
    TensorPlay.Scalar Γ (fun b => (y b).D.scalarBasis)
      (fun b => cellAt (y b) (i b) (x b) (k b) (r b) (s b)) :=
  cellByLift h i hi x ha k _ (alignTable (y := y) _ a e A ht) he r s hr hs

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
