module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionWholeAcross

@[expose] public section

/-! # Lift the returned representative action to the fourth power -/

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



open GI.Vector.Coordinates GI.RAM.Quartic.Elimination
variable (a : ∀ b, (y b).D.activeSlots)
    (ha : Spectral.At Γ (fun b => (y b).D.activeRows) a)
    (g : ∀ b, (y b).D.slotFix (Physical.first (y b).D (a b)))
    (hg : Scan.Table Γ (fun b => (y b).act (g b).val))

include h ha hg

theorem acrossTable :
    Spectral.Table Γ (fun b => (y b).D.scalarBasis)
      (fun b => List.finRange (SlotFrame.extent (y b).D (a b)))
      (fun b => LinearMap.toMatrixAlgEquiv (SlotFrame.tensorBasis (y b).D (a b))
        (fourth (y b).N.powerBase.K (Physical.across (y b).D (a b) (g b))).toLinearMap) := by
  apply Spectral.Table.make (h.data.scalarBasis (fun b => (y b).D))
    ((extent (layers h) a ha).congr fun _ => List.length_finRange.symm)
  intro β Δ e inc r s hr hs
  have q := h.pull e inc
  have c := q.data.scalarBasis (fun b => (y (e b)).D)
  have n := slotDim (layers q) (fun b => a (e b)) (ha.weaken inc)
  have t := acrossEntry q (fun b => a (e b)) (ha.weaken inc) (fun b => g (e b)) (Word.weaken hg inc)
  have u := TensorPlay.tensor c (n.mul n) (TensorPlay.tensor c n t)
  apply (u r s (Spectral.At.fin hr) (Spectral.At.fin hs)).congr
  intro i
  rw [LinearMap.toMatrixAlgEquiv_apply]
  rfl


end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
