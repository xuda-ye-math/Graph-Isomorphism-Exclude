module

public import Isomorphism.LogSquared.CoordinateRAM.SlotTranspose

@[expose] public section

/-! # An inner group element gives the exact dual operator and its inverse -/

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
open GI.LogSquared.Wide.Wire.ModelPlay

variable {B : α → Format} {n : α → ℕ} {D : α → Presentation}
    {R : ∀ i, RepresentationOf (B i) (n i) (D i)}
    (v : CoordinateTable Γ B n D R)
    (e : ∀ i, let _ := (C i).factorEq (a i)
      Decoded (table (C i) (a i)).all (D i).table)

include h ha main hp plain v

open GI.LogSquared.Classical.Natural

theorem decodedDual (g : ∀ i, (D i).G)
    (hg : Scan.Table Γ (fun i => (D i).act (g i))) :
    TensorPlay.Reversible Γ (fun i => (C i).scalarBasis) (fun i => SlotFrame.display (C i) (a i))
      (fun i => (dualAction (GI.LogSquared.Coordinates.Native.image (C i) (a i) (main i))).act
        (innerAction ((C i).movingAut_full (a i)) ((e i).readout (g i)))) :=
  slotReversible h a ha (fun i =>
    (GI.LogSquared.Coordinates.Native.image (C i) (a i) (main i)).act
      (innerAction ((C i).movingAut_full (a i)) ((e i).readout (g i))))
    (decodedMatrix h a ha main hp plain v e g hg)

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
