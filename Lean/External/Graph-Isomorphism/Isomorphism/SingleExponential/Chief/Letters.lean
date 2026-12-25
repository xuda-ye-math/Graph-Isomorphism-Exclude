module

public import Isomorphism.SingleExponential.Chief.Factor
public import Isomorphism.Enumeration.Chief.Move

@[expose] public section

/-!
# Letter permutations from the new presentations

Conjugating displayed upper generators gives the requested lifts
inside one slot or between two slots. The decoder uses the same
numbering of natural points in both computations.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open GI.RAM.First.Affine.Chart
open scoped Classical

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)

variable (a : ∀ i, (C i).activeSlots) (ha : Spectral.At Γ (fun i => (C i).activeRows) a)

open GI.RAM.First.Affine.Chart.Letters

variable (nd : Num Γ d) (main : ∀ _ : α, GI.CFSG.Factors)
    (hl : ∀ i, (C i).needsLetters (a i))

include h ha nd

theorem factorPerm (g : ∀ i, (C i).slotFix (a i)) (hg : Scan.Table Γ (fun i => u i (g i).val)) :
    Scan.Table Γ (fun i => (C i).letterPerm (a i) (main i) (hl i) (g i)) := by
  have r := (h.factorReady a ha nd main hl).decode
    (fun i => (C i).movingAut (a i) (g i))
    (fun i => (C i).upperMove (a i) (a i) (g i).val ((C i).slot_fixed (a i) (g i)))
    (fun i => (C i).upperMove_read (a i) (a i) (g i).val ((C i).slot_fixed (a i) (g i)))
    (h.stationaryLift a main hl g hg)
  apply Word.congr r
  intro i
  exact congrArg (Codec.permutation _).put
    ((C i).decode_letterPerm (a i) (main i) (hl i) (g i))

variable (g : ∀ i, (M i).G) (hg : Scan.Table Γ (fun i => u i (g i)))
    (b : ∀ i, (C i).activeSlots) (hb : Spectral.At Γ (fun i => (C i).activeRows) b)
    (he : ∀ i, (C i).activePerm (g i) (a i) = b i)
    (hl' : ∀ i, (C i).needsLetters (b i))

include hg hb he in
theorem factorMove (v : ∀ i, (C i).lettersOf (b i) (main i) (hl' i))
    (hv : Num Γ (fun i => (v i).val)) :
    Num Γ (fun i => ((C i).letterMove (main i) (g i) (a i) (b i) (he i) (hl i) (hl' i)
      (v i)).val) := by
  have h₁ := h.factorReady b hb nd main hl'
  have h₂ := h.factorReady a ha nd main hl
  exact h₁.image_across h₂
    (fun i => ((C i).movingAt (g i) (a i) (b i) (he i)).symm)
    (fun i => (C i).letterMove (main i) (g i) (a i) (b i) (he i) (hl i) (hl' i))
    (fun i => (C i).letterMove_equiv (main i) (g i) (a i) (b i) (he i) (hl i) (hl' i))
    (fun i => (C i).upperMove (b i) (a i) (g i)⁻¹ (backMove a g b he i))
    (fun i => (C i).upperMove_read (b i) (a i) (g i)⁻¹ (backMove a g b he i))
    (h.crossLift a main hl g hg b he hl') v hv

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers
