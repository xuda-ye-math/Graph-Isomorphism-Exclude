module

public import Isomorphism.LogSquared.CoordinateRAM.LetterFrame
public import Isomorphism.Enumeration.Chief.Move

@[expose] public section

/-! # Transport one natural letter between compressed slots -/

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
variable (nd : Num Γ d) (hl : ∀ i, compress (C i) (a i))

open GI.RAM.First.Affine.Chart.Letters
variable (g : ∀ i, (M i).G) (hg : Scan.Table Γ (fun i => u i (g i)))
    (b : ∀ i, (C i).activeSlots) (hb : Spectral.At Γ (fun i => (C i).activeRows) b)
    (he : ∀ i, (C i).activePerm (g i) (a i) = b i)
    (hl' : ∀ i, compress (C i) (b i))

include h hg he in
theorem crossLift :
    Across Γ (sampleFrame b hl') (sampleFrame a hl) (fun i =>
      (C i).upperMove (b i) (a i) (g i)⁻¹ (Layers.backMove a g b he i)) := by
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

include h ha nd hg hb he in
theorem transportLetter (v : ∀ i, Fin (Physical.count (C i) (b i) (hl' i)))
    (hv : Num Γ (fun i => (v i).val)) :
    Num Γ (fun i => (letterMove (C i) (g i) (a i) (b i) (he i) (hl i) (hl' i)
      (v i)).val) := by
  have h₁ := sampleReady h b hb nd hl'
  have h₂ := sampleReady h a ha nd hl
  exact h₁.image_across h₂
    (fun i => ((C i).movingAt (g i) (a i) (b i) (he i)).symm)
    (fun i => letterMove (C i) (g i) (a i) (b i) (he i) (hl i) (hl' i))
    (fun i => letterMove_equiv (C i) (g i) (a i) (b i) (he i) (hl i) (hl' i))
    (fun i => (C i).upperMove (b i) (a i) (g i)⁻¹ (Layers.backMove a g b he i))
    (fun i => (C i).upperMove_read (b i) (a i) (g i)⁻¹ (Layers.backMove a g b he i))
    (crossLift h a hl g hg b he hl') v hv


end GI.LogSquared.Wide.Wire.CoordinatePlay
end
