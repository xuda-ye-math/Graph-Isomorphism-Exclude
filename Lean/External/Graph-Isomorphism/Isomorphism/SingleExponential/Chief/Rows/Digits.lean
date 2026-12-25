module

public import Isomorphism.SingleExponential.Chief.Complement
public import GITheory.Bound.SingleExponential.Scale
public import Isomorphism.Enumeration.Chief.Rows.Read
public import Isomorphism.SingleExponential.Chief.Rows.Width

@[expose] public section

/-!
# Numbering joint rows and reading their digits

The native dimension bounds the full product of the radices. Every
subset counter runs inside the single exponential. An active position
without a letter action has radix one.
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

variable (nd : Num Γ d)
    (hw : Num Γ (fun i => GI.SingleExponential.workScale (d i))) (main : ∀ _ : α, GI.CFSG.Factors)

include h nd hw

theorem activeRadixAt (a : ∀ i, (C i).activeSlots)
    (ha : Spectral.At Γ (fun i => (C i).activeRows) a) :
    Num Γ (fun i => ((C i).activeDigit (main i) (a i)).count) := by
  let P := fun i => (C i).needsLetters (a i)
  apply Axes.branch (P := P) (h.hasLetters a ha nd)
  · let e := @Subtype.val α P
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    have hn := (h.weaken inc).factorLetters (fun z => a (e z)) (ha.weaken inc)
      (nd.reindex e) (fun z => main (e z)) (fun z => z.property)
    have ht := (h.weaken inc).chosenWidthAt (fun z => a (e z)) (ha.weaken inc)
      (nd.reindex e) (hw.reindex e) (fun z => main (e z))
      (fun z => z.property)
    exact (Masks.count hn (hw.reindex e)
      (fun z => (C (e z)).binary_single (main (e z)) (a (e z)) z.property) ht).congr
      fun z => ((C (e z)).activeDigit_count (main (e z)) (a (e z)) z.property).symm
  · apply (Num.const _ 1).congr
    intro z
    rw [Frame.Chief.activeDigit,dite_eq_right z.property]
    rfl

theorem axisEntryAt (j : ∀ i, Fin (C i).axes.length) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => (C i).radix (main i) ((C i).axes.get (j i))) := by
  refine Axes.entry (ys := fun i => (C i).lineSlots) (fun i => (C i).radix (main i))
    h.activeLength ?_ ?_ j hj
  · intro β Δ e inc z hz
    exact (h.weaken inc).activeRadixAt (nd.weaken inc) (hw.weaken inc)
      (fun t => main (e t)) (fun t => (z t).1) hz
  · intro β Δ e inc k hk
    exact (h.weaken inc).widthAt (j := k) hk

theorem jointRadicesAt : Radix.Entries (Γ := Γ) (fun i => (C i).radix (main i))
    (fun i => (C i).axes) := by
  intro β Δ e inc j hj
  exact (h.weaken inc).axisEntryAt (nd.weaken inc) (hw.weaken inc)
    (fun t => main (e t)) j hj

theorem jointCountAt : Num Γ (fun i => ((C i).jointRows (main i)).length) := by
  let k := fun i => (C i).axes.length
  exact Radix.size (fun i => (C i).radix (main i)) (fun i => (C i).axes)
    (Cap.fixed_power h.data.dimension 132) (fun i => (C i).jointRows_bound (main i))
    (Axes.length h.activeLength h.lineLength)
    ((h.liftFin k).axisEntryAt (nd.liftFin k) (hw.liftFin k)
      (fun z => main z.1) Sigma.snd (Num.finIndex Γ k))

variable (r : ∀ i, Fin ((C i).jointRows (main i)).length) (hr : Num Γ (fun i => (r i).val))

include hr

theorem jointDigitAt (b : ∀ i, (C i).activeSlots × Fin 4 ⊕ (C i).otherSlots)
    (hb : Spectral.At Γ (fun i => (C i).axes) b) :
    Num Γ (fun i => (((C i).jointRows (main i)).get (r i) (b i)).val) := by
  obtain ⟨j,hj,e⟩ := hb
  apply (Radix.digit (fun i => (C i).radix (main i)) (fun i => (C i).axes)
    (Cap.fixed_power h.data.dimension 132) (fun i => (C i).jointRows_bound (main i))
    (h.jointRadicesAt nd hw main) (Axes.length h.activeLength h.lineLength)
    (fun i => (C i).axes_spec.nodup) (k := r) hr (j := j) hj).congr
  intro i
  exact congrArg (fun x => (((C i).jointRows (main i)).get (r i) x).val) (e i)

theorem lineDigitAt (b : ∀ i, (C i).otherSlots)
    (hb : Spectral.At Γ (fun i => (C i).lineSlots) b) :
    Num Γ (fun i => (((C i).jointRows (main i)).get (r i) (.inr (b i))).val) :=
  h.jointDigitAt nd hw main r hr (fun i => .inr (b i))
    (Axes.spectral h.activeLength hb)

variable (a : ∀ i, (C i).activeSlots) (ha : Spectral.At Γ (fun i => (C i).activeRows) a)

include ha in
theorem retainedAt (hl : ∀ i, (C i).needsLetters (a i)) (j : α → Fin 4)
    (hj : Num Γ (fun i => (j i).val))
    (v : ∀ i, (C i).lettersOf (a i) (main i) (hl i)) (hv : Num Γ (fun i => (v i).val)) :
    Num Γ (fun i => bit (v i ∈ ((C i).atRow (main i) (r i)).sets (a i) (hl i) (j i))) := by
  have hk := h.jointDigitAt nd hw main r hr (fun i => .inl (a i,j i))
    (Axes.active (k := j) ha hj)
  choose l el es using fun i => (C i).read_mask (main i) (a i) (hl i) (r i) (j i)
  have ht := h.chosenWidthAt a ha nd hw main hl
  have hn := h.factorLetters a ha nd main hl
  apply (Masks.mem hn hw (fun i => (C i).binary_single (main i) (a i) (hl i)) ht l
    (hk.congr fun i => (el i).symm) v hv).congr
  intro i
  rw [es i]

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

end
