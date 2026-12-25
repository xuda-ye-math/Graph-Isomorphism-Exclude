module

public import Isomorphism.LogSquared.CoordinateRAM.FirstWord
public import Isomorphism.LogSquared.CoordinateRAM.SlotRead
public import GIReduce.LogSquared.Coordinates.SlotProjective

@[expose] public section

/-! # Matrix of the canonical word for a represented inner or outer automorphism -/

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

variable (main : ∀ _ : α, GI.CFSG)
    (hp : Num Γ (fun i => (Scales.mk (d i)).P))
    (plain : ∀ i, ¬compress (C i) (a i))

open GI.FiniteAlgebra Module GI.RAM.Quartic.Elimination

variable [∀ i, Nontrivial (M i).V]
include h ha main hp plain

theorem firstEntry (g : ∀ i, (C i).slotFix (a i))
    (hg : Scan.Table Γ (fun i => u i (g i).val))
    (r s : ∀ i, Fin (finrank (M i).powerBase.K ((C i).movingSpace (a i))))
    (hr : Num Γ (fun i => (r i).val)) (hs : Num Γ (fun i => (s i).val)) :
    Word Γ (fun i => row (Coordinates.fromBasis (C i).scalarBasis).tests
      (LinearMap.toMatrixAlgEquiv (SlotFrame.display (C i) (a i))
        (((SlotFrame.projective (C i) (a i) (main i)).act
          (((C i).movingAut (a i)).rangeRestrict (g i))).toLinearMap) (r i) (s i))) :=
  slotEntry h a ha (fun i => firstLift (C i) (a i)
    (((C i).movingAut (a i)).rangeRestrict (g i))) (firstWord h a ha main hp plain g hg)
    r s hr hs

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
