module

public import Isomorphism.LogSquared.CoordinateRAM.InnerTest
public import GIReduce.LogSquared.Coordinates.WholeGate

@[expose] public section

/-! # Choose the local restriction from the recognition result -/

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

variable [∀ i, Nontrivial (M i).V]

variable (g : ∀ i, (C i).slotFix (a i))
    (hg : Scan.Table Γ (fun i => u i (g i).val))

include h ha hg main hp plain

theorem permittedWord :
    Num Γ (fun i => bit (Physical.permitted (C i) (a i) (g i))) := by
  have w := encodedOutcome h a ha main hp plain
  have miss : Num Γ (fun i => bit (outcome (C i) (a i) = none)) := by
    apply (bit_isZero w.length).congr
    intro i
    cases outcome (C i) (a i) <;> simp [MatchPlay.resultCode]
  have id := trivialAut h a ha g hg
  have ok := bit_and (bit_not miss) (innerMember h a ha main hp plain g hg)
  apply (bit_not (bit_and (bit_not id) (bit_not ok))).congr
  intro i
  apply congrArg bit
  apply propext
  unfold Physical.permitted
  rw [← not_or,not_not]

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
