module

public import Isomorphism.LogSquared.CoordinateRAM.FormInputs
public import Isomorphism.LogSquared.CoordinateRAM.PointActionInducedEntry
public import Isomorphism.LogSquared.RecoveryRAM.Visible

@[expose] public section

/-! # Read the entire measured fourth power from a realizing permutation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.LogSquared.Coordinates.Native Module
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical
namespace SampleChart
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (a : ∀ b, (y b).D.activeSlots)
    (ha : Spectral.At Γ (fun b => (y b).D.activeRows) a)
    (g : ∀ b, (y b).D.slotFix (a b)) (hg : Scan.Table Γ (fun b => (y b).act (g b).val))

include h ha hg in
theorem measuredTable :
    Spectral.Table Γ (fun b => (y b).D.scalarBasis)
      (fun b => List.finRange (SlotFrame.extent (y b).D (a b)))
      (fun b => LinearMap.toMatrixAlgEquiv (SlotFrame.tensorBasis (y b).D (a b))
        (SlotFrame.moved (y b).D (a b) (g b)).toLinearMap) := by
  apply Spectral.Table.make (h.data.scalarBasis (fun b => (y b).D))
    ((extent (layers h) a ha).congr fun _ => List.length_finRange.symm)
  intro β Δ e inc r s hr hs
  have u := tensorAction (layers (h.pull e inc)) (fun i => a (e i)) (ha.weaken inc)
    (fun i => g (e i)) (Word.weaken hg inc)
  apply (u r s (Spectral.At.fin hr) (Spectral.At.fin hs)).congr
  intro i
  rw [LinearMap.toMatrixAlgEquiv_apply]
  rfl

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
