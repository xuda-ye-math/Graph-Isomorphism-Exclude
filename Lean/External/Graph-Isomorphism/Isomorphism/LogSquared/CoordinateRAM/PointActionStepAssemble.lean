module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepOrdinals
public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepPort

@[expose] public section

/-! # Read the designated entry from a measured operator -/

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


theorem cellEntry (v : ChiefJob) (j : Index v) (z : Block v j)
    (m : Fin (cellCount v j z)) (r s : Fin (cellWidth v j z)) :
    Entry v j (baseSlot v j z) (actionAt v j z m) r.val s.val (cellAt v j z m r s) :=
  matchOrdinals v j z m r s

open SampleChart GI.RAM.Quartic.Elimination
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))
    (x : ∀ b, Block (y b) (i b))
    (ha : Spectral.At Γ (fun b => (y b).D.activeRows)
      (fun b => baseSlot (y b) (i b) (x b)))
    (k : ∀ b, Fin (cellCount (y b) (i b) (x b)))


variable (A : ∀ b, Physical.ActiveEnd (y b).D (baseSlot (y b) (i b) (x b)))
    (ht : ActiveTable Γ (y := y) (fun b => baseSlot (y b) (i b) (x b)) A)
    (he : ∀ b, Descends (y b) (i b) (baseSlot (y b) (i b) (x b)) (A b)
      (actionAt (y b) (i b) (x b) (k b)))

set_option maxHeartbeats 950000 in
include h hi ha ht he in
theorem cellByLift (r s : ∀ b, Fin (cellWidth (y b) (i b) (x b)))
    (hr : Num Γ (fun b => (r b).val)) (hs : Num Γ (fun b => (s b).val)) :
    TensorPlay.Scalar Γ (fun b => (y b).D.scalarBasis)
      (fun b => cellAt (y b) (i b) (x b) (k b) (r b) (s b)) :=
  readEntry h i hi (fun b => baseSlot (y b) (i b) (x b)) ha A
    (fun b => actionAt (y b) (i b) (x b) (k b)) ht he (fun b => (r b).val) (fun b => (s b).val)
    hr hs (fun b => cellAt (y b) (i b) (x b) (k b) (r b) (s b))
    (fun b => cellEntry (y b) (i b) (x b) (k b) (r b) (s b))

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
