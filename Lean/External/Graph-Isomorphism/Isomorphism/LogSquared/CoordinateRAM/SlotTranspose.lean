module

public import Isomorphism.LogSquared.CoordinateRAM.DualRead
public import Isomorphism.LogSquared.CoordinateRAM.LinkedMatrices
public import Isomorphism.LogSquared.CoordinateRAM.TensorAction

@[expose] public section

/-! # Read both directions of a dual slot action from one matrix -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Models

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
variable
    (A : ∀ i, (C i).movingSpace (a i) ≃ₗ[(M i).powerBase.K] (C i).movingSpace (a i))
    (hw : Word Γ (fun i => row (Coordinates.fromBasis (SlotFrame.frame (C i) (a i))).tests
      (A i).toLinearMap))
include h ha hw

theorem slotMatrixRead :
    TensorPlay.Read Γ (fun i => (C i).scalarBasis) (fun i => SlotFrame.display (C i) (a i)) A := by
  intro r s hr hs
  let _ : ∀ i, Nontrivial ((C i).movingSpace (a i)) := fun i => SlotFrame.positive (C i) (a i)
  apply (CornerPlay.entry (slotRing h a ha) (slotDim h a ha) (slotSpace h a ha)
    (fun i => SlotFrame.column (C i) (a i))
    (fun i => (A i).toLinearMap) hw r s hr hs).congr
  intro i
  rw [LinearMap.toMatrixAlgEquiv_apply]
  rfl

theorem slotTranspose :
    TensorPlay.Operates Γ (fun i => (C i).scalarBasis) (fun i => SlotFrame.display (C i) (a i))
      (fun i => (A i).dualMap) := by
  intro β Δ e t y hy γ Θ d o j hj
  refine TensorPlay.dualRead (b := fun i => SlotFrame.display (C i) (a i)) (a := A)
    (h.data.scalarBasis C) (slotDim h a ha) ?_ e t y (@hy) d o j hj
  intro δ Ξ l v
  exact slotMatrixRead (h.weaken v) (fun z => a (l z)) (ha.weaken v)
    (fun z => A (l z)) (hw.weaken v)

theorem slotReversible :
    TensorPlay.Reversible Γ (fun i => (C i).scalarBasis) (fun i => SlotFrame.display (C i) (a i))
      (fun i => (A i).symm.dualMap) := by
  let _ : ∀ i, Nontrivial ((C i).movingSpace (a i)) := fun i => SlotFrame.positive (C i) (a i)
  have hi := (CornerPlay.inner (slotRing h a ha) (fun i => (A i).toLinearMap) hw).congr
    fun i => congrArg (row (Coordinates.fromBasis (SlotFrame.frame (C i) (a i))).tests)
      (Corners.exactInverse _ (A i))
  constructor
  · intro β Δ e t y hy γ Θ d o j hj
    exact slotTranspose h a ha (fun i => (A i).symm) hi e t y (@hy) d o j hj
  · intro β Δ e t y hy γ Θ d o j hj
    exact slotTranspose h a ha A hw e t y (@hy) d o j hj

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
