module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepEquiv

@[expose] public section

/-! # Separate scalar identification from the quotient chart -/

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
    (a : ∀ b, (y b).D.activeSlots)
    (ha : Spectral.At Γ (fun b => (y b).D.activeRows) a)
    (A : ∀ b, Physical.ActiveEnd (y b).D (a b))
    (T : ∀ b, (frame (y b) (i b)).R.spaceAt (a b) ≃ₗ[(y b).N.powerBase.K]
      (frame (y b) (i b)).R.spaceAt (a b))
    (ht : Spectral.Table Γ (fun b => (y b).D.scalarBasis)
      (fun b => List.finRange (SlotFrame.extent (y b).D (a b)))
      (fun b => LinearMap.toMatrixAlgEquiv (SlotFrame.tensorBasis (y b).D (a b)) (A b)))
    (he : ∀ b v, (frame (y b) (i b)).R.projectAt (a b) (A b v) =
      T b ((frame (y b) (i b)).R.projectAt (a b) v))


include h hi ha ht he in
theorem atScalar (r s : ∀ b, Fin (Tape.activeWidth (y b).D (y b).covers (y b).main
    (atRow (y b) (i b)) (a b)))
    (hr : Num Γ (fun b => (r b).val)) (hs : Num Γ (fun b => (s b).val))
    (v : ∀ b, (y b).N.powerBase.K)
    (hv : ∀ b, let c := Tape.activeBasis (y b).D (y b).covers (y b).main (atRow (y b) (i b)) (a b)
               c.repr (T b (c (s b))) (r b) = v b) :
    TensorPlay.Scalar Γ (fun b => (y b).D.scalarBasis) v := by
  unfold TensorPlay.Scalar
  refine Word.congr (atEquiv h i hi a ha A T ht he r s hr hs) ?_
  intro b
  exact congrArg (row (Coordinates.fromBasis (y b).D.scalarBasis).tests) (hv b)

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
