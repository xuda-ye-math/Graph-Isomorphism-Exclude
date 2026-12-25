module

public import Isomorphism.Enumeration.Chief.Letters
public import Isomorphism.Enumeration.Chief.Across

@[expose] public section

/-!
# Computing a letter change between different active slots

The right action reads from the destination slot. Conjugating by
the inverse word gives the required lift from that presentation back
to the source. Direct comparison of the two profiles recovers the
same bijection as the natural alternating model.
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
    [∀ i, Nontrivial (M i).V]

variable (a : ∀ i, (C i).activeSlots) (ha : Spectral.At Γ (fun i => (C i).activeRows) a)

open GI.Enumeration GI.RAM.First.Affine.Chart.Letters

variable (nd : Num Γ d) (hw : Num Γ (fun i => workScale (d i)))
    (main : ∀ _ : α, GI.CFSG.Factors) (hl : ∀ i, (C i).needsLetters (a i))

variable (g : ∀ i, (M i).G) (hg : Scan.Table Γ (fun i => u i (g i)))
    (b : ∀ i, (C i).activeSlots) (hb : Spectral.At Γ (fun i => (C i).activeRows) b)
    (he : ∀ i, (C i).activePerm (g i) (a i) = b i)
    (hl' : ∀ i, (C i).needsLetters (b i))

omit [∀ i, Nontrivial (M i).V] [∀ i, DecidableEq (P i)] in
include he in
theorem backMove (i : α) : (C i).activePerm (g i)⁻¹ (b i) = a i := by
  rw [map_inv,← he i]
  exact Equiv.symm_apply_apply _ _

include h hg he in
omit [∀ i, Nontrivial (M i).V] in
theorem crossLift :
    Across Γ (letterFrame b main hl') (letterFrame a main hl) (fun i =>
      (C i).upperMove (b i) (a i) (g i)⁻¹ (backMove a g b he i)) := by
  have ht := h.wordNumber g hg
  intro β Δ e r hr y hy
  have hn := (h.data.degree.congr (fun i => (h.view i).size.symm)).pull e r hr
  have t : Scan.Table Δ (fun z => (M (e z)).numbered.toPerm (g (e z))) := Word.pull ht e r hr
  have hy' : Scan.Table Δ (fun z => (M (e z)).numbered.toPerm (y z).val) := hy
  apply Word.congr (((t.inv hn).mul hy' hn).mul t hn)
  intro z
  apply congrArg (Codec.permutation _).put
  let π := (M (e z)).numbered.toPerm
  change _ = π ((g (e z))⁻¹ * (y z).val * ((g (e z))⁻¹)⁻¹)
  rw [inv_inv,map_mul,map_mul,map_inv]

include h ha nd hw hg hb he in
theorem letterMove (v : ∀ i, (C i).lettersOf (b i) (main i) (hl' i))
    (hv : Num Γ (fun i => (v i).val)) :
    Num Γ (fun i => ((C i).letterMove (main i) (g i) (a i) (b i) (he i) (hl i) (hl' i)
      (v i)).val) := by
  have h₁ := h.lettersReady b hb nd hw main hl'
  have h₂ := h.lettersReady a ha nd hw main hl
  exact h₁.image_across h₂
    (fun i => ((C i).movingAt (g i) (a i) (b i) (he i)).symm)
    (fun i => (C i).letterMove (main i) (g i) (a i) (b i) (he i) (hl i) (hl' i))
    (fun i => (C i).letterMove_equiv (main i) (g i) (a i) (b i) (he i) (hl i) (hl' i))
    (fun i => (C i).upperMove (b i) (a i) (g i)⁻¹ (backMove a g b he i))
    (fun i => (C i).upperMove_read (b i) (a i) (g i)⁻¹ (backMove a g b he i))
    (h.crossLift a main hl g hg b he hl') v hv

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

end
