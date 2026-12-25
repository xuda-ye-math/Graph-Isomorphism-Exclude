module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionWholeMeasured
public import GIReduce.LogSquared.Coordinates.WholeAlong

@[expose] public section

/-! # Read the transported local action in the original slot -/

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

theorem acrossWord :
    Word Γ (fun b => row (y b).N.coords.endomorphisms.tests
      (SlotFrame.rep (y b).D (a b) (Physical.across (y b).D (a b) (g b)).toLinearMap)) := by
  obtain ⟨hf,ht⟩ := orbitData (layers h) a ha
  have w := h.data.conjugateRow (fun b => (y b).view)
    (fun b => (orbits (y b).D).transport (a b)) ht
    (fun b => (y b).D.activeImplementation (Physical.first (y b).D (a b)) (g b))
    ((layers h).activeImplementation _ hf g hg)
  exact w.congr fun b => congrArg (row (y b).N.coords.endomorphisms.tests)
    (Physical.across_read (y b).D (a b) (g b)).symm

theorem acrossEntry : TensorPlay.Read Γ (fun b => (y b).D.scalarBasis)
    (fun b => SlotFrame.display (y b).D (a b)) (fun b => Physical.across (y b).D (a b) (g b)) := by
  let _ : ∀ b, Nontrivial ((y b).D.movingSpace (a b)) :=
    fun b => SlotFrame.positive (y b).D (a b)
  have hx := slotPull (layers h) a ha
    (fun b => (Physical.across (y b).D (a b) (g b)).toLinearMap) (acrossWord h a ha g hg)
  intro r s hr hs
  apply (CornerPlay.entry (slotRing (layers h) a ha) (slotDim (layers h) a ha)
    (slotSpace (layers h) a ha) (fun b => SlotFrame.column (y b).D (a b))
    (fun b => (Physical.across (y b).D (a b) (g b)).toLinearMap) hx r s hr hs).congr
  intro b
  rw [LinearMap.toMatrixAlgEquiv_apply]
  rfl

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
