module

public import GITheory.FPT.Classification
public import GIMachine.Quartic.Affine.Spectral.Line
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Recover

@[expose] public section

/-!
# Reading a label image by testing all positions

The generator acts through its inverse. Only the two digits of the
queried rows are needed for the local test at a given position. The
order of the moving slots plays no role in the resulting permutation.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates.Decompose.Effective LabelScheme
open scoped Classical

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief}

variable [∀ i, Nontrivial (M i).V]

private theorem checked_all {X : Type} (l : List X) (h : Listing l) (s : X → Prop) :
    (∀ k : Fin l.length, s (l.get k)) ↔ ∀ x, s x := by
  refine ⟨fun f x => ?_,fun f k => f (l.get k)⟩
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (h.full x)
  exact f i

namespace Layers

variable (h : Layers Γ u x C)

include h in
theorem lineComparison (j : ∀ i, (C i).otherSlots)
    (hj : Num Γ (fun i => (j i).val.val))
    (g : ∀ i, (M i).G) (hg : Scan.Table Γ (fun i => u i (g i)))
    (a b : ∀ i, Fin ((C i).lineCount (j i)))
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val)) :
    Num Γ (fun i => bit ((C i).testLine (j i) (g i) (a i) (b i) = true)) := by
  exact h.data.testLine h.view C j
    (h.survey.level (fun i => (j i).val.castSucc) hj)
    (h.survey.level (fun i => (j i).val.succ) (hj.add (Num.const _ 1))) g hg (i := a) (k := b) ha hb

variable [∀ i, DecidableEq (P i)]
    (s : ∀ i, List (C i).activeSlots) (hs : ∀ i, Listing (s i))
    (hd : ∀ i, 5 ≤ d i) (main : ∀ _ : α, GI.CFSG.Factors)

include h

set_option maxHeartbeats 680000 in
theorem image (g : ∀ i, (M i).G) (hg : Scan.Table Γ (fun i => u i (g i)))
    (r k : ∀ i, Fin (C i).lineRows.length)
    (hr : Num Γ (fun i => (r i).val)) (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => bit (((C i).spectralTable (s i) (hs i) (hd i) (main i)).val.plan.chart.labels.toPerm
      (g i) (r i) = k i)) := by
  have hinv : Scan.Table Γ (fun i => u i (g i)⁻¹) := by
    apply Word.congr (hg.inv h.data.degree)
    intro i
    simp only [map_inv]
  let l := fun i => (C i).lineSlots.length
  let q := fun i (j : (C i).otherSlots) => (C i).testLine j (g i)⁻¹
    ((C i).lineRows.get (r i) j) ((C i).lineRows.get (k i) j) = true
  have w := h.liftFin l
  have pos := Num.finIndex Γ l
  have test := w.lineComparison (fun z => (C z.1).lineSlots.get z.2)
    (w.lineAt (j := Sigma.snd) pos) (fun z => (g z.1)⁻¹) (hinv.liftFin l)
    (fun z => (C z.1).lineRows.get (r z.1) ((C z.1).lineSlots.get z.2))
    (fun z => (C z.1).lineRows.get (k z.1) ((C z.1).lineSlots.get z.2))
    (w.coordinate (r := fun z => r z.1) (j := Sigma.snd) (hr.liftFin l) pos)
    (w.coordinate (r := fun z => k z.1) (j := Sigma.snd) (hk.liftFin l) pos)
  apply (bit_forall (q := fun i j => q i ((C i).lineSlots.get j)) h.lineLength test).congr
  intro i
  apply congrArg bit
  exact propext ((checked_all _ (C i).lineSlots_spec (q i)).trans
    ((C i).spectral_image (s i) (hs i) (hd i) (main i) (r i) (k i) (g i)).symm)

set_option maxHeartbeats 650000 in
theorem permutation (g : ∀ i, (M i).G) (hg : Scan.Table Γ (fun i => u i (g i))) :
    Scan.Table Γ (fun i =>
      ((C i).spectralTable (s i) (hs i) (hd i) (main i)).val.plan.chart.labels.toPerm (g i)) := by
  apply recover (m := fun i => (C i).lineRows.length) _ h.count
  intro β Δ e inc r k hr hk
  exact (h.weaken inc).image (fun z => s (e z)) (fun z => hs (e z)) (fun z => hd (e z))
    (fun z => main (e z)) (fun z => g (e z)) (Word.weaken hg inc) r k hr hk

set_option maxHeartbeats 650000 in
theorem generators : PermList Γ (fun i => (M i).gens.map
    ((C i).spectralTable (s i) (hs i) (hd i) (main i)).val.plan.chart.labels.toPerm) := by
  let l := fun i => (M i).gens
  let n := fun i => (l i).length
  apply permList (m := fun i => (C i).lineRows.length) l _ h.data.count
  exact (h.liftFin n).permutation (fun z => s z.1) (fun z => hs z.1)
    (fun z => hd z.1) (fun z => main z.1) (fun z => (l z.1).get z.2)
    ((h.data.liftFin n).generator Sigma.snd (Num.finIndex Γ n))

end Layers
end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
