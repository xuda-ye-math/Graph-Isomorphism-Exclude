module

public import Isomorphism.LogSquared.CoordinateRAM.TensorAction
public import GIReduce.LogSquared.Coordinates.ExactInverse

@[expose] public section

/-! # Read the exact inverse matrix needed for the contragredient action -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates.Native
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open GI.RAM.First.Affine.Chart GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
open GI.RAM.First.Quartic.Inflation.Affine
open scoped _root_.Classical

variable {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, GI.Vector.Affine.Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)
    (a : ∀ i, (C i).activeSlots) (ha : Spectral.At Γ (fun i => (C i).activeRows) a)

open GI.FiniteAlgebra Module GI.RAM.Quartic.Elimination


variable [∀ i, Nontrivial (M i).V] (g : ∀ i, (C i).slotFix (a i))
    (hg : Scan.Table Γ (fun i => u i (g i).val))

include h ha hg

theorem inverseRead :
    TensorPlay.Read Γ (fun i => (C i).scalarBasis)
      (fun i => SlotFrame.display (C i) (a i)) (fun i => (SlotFrame.action (C i) (a i) (g i)).symm) := by
  intro r s hr hs
  let _ : ∀ i, Nontrivial ((C i).movingSpace (a i)) := fun i => SlotFrame.positive (C i) (a i)
  have hd := (h.activeDegree a ha).congr fun i => (SlotFrame.dim (C i) (a i)).symm
  have hx := slotPull h a ha (fun i => SlotFrame.lift (C i) (a i) (g i))
    ((h.activeImplementation a ha g hg).congr fun i =>
      congrArg (row (M i).coords.endomorphisms.tests)
        (SlotFrame.lift_read (C i) (a i) (g i)).symm)
  let v := fun i => SlotFrame.action (C i) (a i) (g i)
  have hw := CornerPlay.inner (slotRing h a ha) (fun i => (v i).toLinearMap) hx
  have hi := Word.congr hw (fun i => congrArg
    (row (Coordinates.fromBasis (SlotFrame.frame (C i) (a i))).tests)
    (Corners.exactInverse _ (v i)))
  apply (CornerPlay.entry (slotRing h a ha) hd (slotSpace h a ha)
    (fun i => SlotFrame.column (C i) (a i))
    (fun i => (v i).symm.toLinearMap) hi r s hr hs).congr
  intro i
  rw [LinearMap.toMatrixAlgEquiv_apply]
  rfl

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
