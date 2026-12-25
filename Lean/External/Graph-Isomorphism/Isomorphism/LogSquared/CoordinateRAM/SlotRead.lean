module

public import Isomorphism.LogSquared.CoordinateRAM.SlotAlgebra
public import GIReduce.LogSquared.Coordinates.SlotLift

@[expose] public section

/-! # A local projective matrix entry from the original chief survey -/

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

theorem slotEntry (r s : ∀ i, Fin (finrank (M i).powerBase.K ((C i).movingSpace (a i))))
    (hr : Num Γ (fun i => (r i).val)) (hs : Num Γ (fun i => (s i).val)) :
    Word Γ (fun i => row (Coordinates.fromBasis (C i).scalarBasis).tests
      (SlotFrame.entry (C i) (a i) (g i) (r i) (s i))) := by
  let _ : ∀ i, Nontrivial ((C i).movingSpace (a i)) := fun i => SlotFrame.positive (C i) (a i)
  have hd := (h.activeDegree a ha).congr fun i => (SlotFrame.dim (C i) (a i)).symm
  have hx := slotPull h a ha (fun i => SlotFrame.lift (C i) (a i) (g i))
    ((h.activeImplementation a ha g hg).congr fun i =>
      congrArg (row (M i).coords.endomorphisms.tests)
        (SlotFrame.lift_read (C i) (a i) (g i)).symm)
  exact CornerPlay.entry (slotRing h a ha) hd (slotSpace h a ha)
    (fun i => SlotFrame.column (C i) (a i))
    (fun i => SlotFrame.lift (C i) (a i) (g i)) hx r s hr hs

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
