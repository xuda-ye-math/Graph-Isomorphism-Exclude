module

public import Isomorphism.LogSquared.CoordinateRAM.SlotRead
public import Isomorphism.LogSquared.CoordinateRAM.FormApply
public import GIReduce.LogSquared.Coordinates.SlotTensor

@[expose] public section

/-! # Read the fourth power of a stationary matrix directly from its representative -/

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

include h ha
omit [∀ i, Nontrivial (M i).V] in
theorem slotDim : Num Γ (fun i => SlotFrame.size (C i) (a i)) :=
  (h.activeDegree a ha).congr fun i => (SlotFrame.dim (C i) (a i)).symm

omit [∀ i, Nontrivial (M i).V] in
theorem extent : Num Γ (fun i => SlotFrame.extent (C i) (a i)) := by
  have hw := (slotDim h a ha).mul (slotDim h a ha)
  exact hw.mul hw

include hg in
theorem tensorAction : TensorPlay.Read Γ (fun i => (C i).scalarBasis)
    (fun i => SlotFrame.tensorBasis (C i) (a i)) (fun i => SlotFrame.moved (C i) (a i) (g i)) := by
  have n := slotDim h a ha
  have hc := h.data.scalarBasis C
  have e : TensorPlay.Read Γ (fun i => (C i).scalarBasis)
      (fun i => SlotFrame.display (C i) (a i)) (fun i => SlotFrame.action (C i) (a i) (g i)) := by
    intro r s hr hs
    apply (slotEntry h a ha g hg r s hr hs).congr
    intro i
    rw [SlotFrame.entry,LinearMap.toMatrixAlgEquiv_apply]
    rfl
  exact TensorPlay.tensor hc (n.mul n) (TensorPlay.tensor hc n e)

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
