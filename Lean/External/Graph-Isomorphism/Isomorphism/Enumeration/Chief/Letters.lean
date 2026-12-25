module

public import Isomorphism.Enumeration.Chief.Frame
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.UpperMotion

@[expose] public section

/-!
# The natural permutation of a stationary word

The regular presentation is displayed on the original numbered
domain. Conjugating an upper generator there supplies the lift used
by the finite three-cycle decoder.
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

include h in
omit [∀ i, Nontrivial (M i).V] in
theorem wordNumber (g : ∀ i, (M i).G) (hg : Scan.Table Γ (fun i => u i (g i))) :
    Scan.Table Γ (fun i => (M i).numbered.toPerm (g i)) :=
  Word.congr hg fun i => Seed.Recognition.table (h.view i) (g i)

variable (g : ∀ i, (C i).slotFix (a i)) (hg : Scan.Table Γ (fun i => u i (g i).val))

include h hg in
omit [∀ i, Nontrivial (M i).V] in
theorem stationaryLift :
    Lifted Γ (letterFrame a main hl) (fun i =>
      (C i).upperMove (a i) (a i) (g i).val ((C i).slot_fixed (a i) (g i))) := by
  have ht := h.wordNumber (fun i => (g i).val) hg
  intro β Δ e r hr y hy
  have hn := (h.data.degree.congr (fun i => (h.view i).size.symm)).pull e r hr
  have t : Scan.Table Δ (fun z => (M (e z)).numbered.toPerm (g (e z)).val) := Word.pull ht e r hr
  have hy' : Scan.Table Δ (fun z => (M (e z)).numbered.toPerm (y z).val) := hy
  apply Word.congr ((t.mul hy' hn).mul (t.inv hn) hn)
  intro z
  apply congrArg (Codec.permutation _).put
  let π := (M (e z)).numbered.toPerm
  change _ = π ((g (e z)).val * (y z).val * (g (e z)).val⁻¹)
  rw [map_mul,map_mul,map_inv]

include h ha nd hw hg in
theorem letterPerm :
    Scan.Table Γ (fun i => (C i).letterPerm (a i) (main i) (hl i) (g i)) := by
  have ready := h.lettersReady a ha nd hw main hl
  have r := ready.decode
    (fun i => (C i).movingAut (a i) (g i))
    (fun i => (C i).upperMove (a i) (a i) (g i).val ((C i).slot_fixed (a i) (g i)))
    (fun i => (C i).upperMove_read (a i) (a i) (g i).val ((C i).slot_fixed (a i) (g i)))
    (h.stationaryLift a main hl g hg)
  apply Word.congr r
  intro i
  exact congrArg (Codec.permutation _).put
    ((C i).decode_letterPerm (a i) (main i) (hl i) (g i))

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

end
