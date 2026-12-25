module

public import Isomorphism.LogSquared.CoordinateRAM.InverseRead
public import Isomorphism.LogSquared.CoordinateRAM.DualOrbit
public import Isomorphism.LogSquared.CoordinateRAM.FirstMatrix

@[expose] public section

/-! # Inverse matrices for the exact quotient representatives -/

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

theorem quotientInverses :
    TensorPlay.InverseTable Γ (fun i => (C i).scalarBasis)
      (fun i => SlotFrame.display (C i) (a i))
      (fun i => ((C i).movingAut (a i)).rangeRestrict)
      (fun i => (u i).comp ((C i).slotFix (a i)).subtype)
      (fun i => SlotFrame.projective (C i) (a i) (main i)) := by
  intro β Δ e v g hg
  have hw := firstWord (h.weaken v) (fun z => a (e z)) (ha.weaken v)
    (fun z => main (e z)) (hp.weaken v) (fun z => plain (e z)) g hg
  exact inverseRead (h.weaken v) (fun z => a (e z)) (ha.weaken v)
    (fun z => firstLift (C (e z)) (a (e z))
      (((C (e z)).movingAut (a (e z))).rangeRestrict (g z))) hw

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
