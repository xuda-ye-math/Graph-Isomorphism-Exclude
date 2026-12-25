module

public import Isomorphism.Enumeration.Chief.Rows.Read
public import Isomorphism.Enumeration.Chief.Move
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Rows.Comparison
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Images

@[expose] public section

/-!
# Moving the four retained subsets

One letter at a time suffices for comparing subsets. On an unrecognized
slot the only possible label matches without any letter test.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open GI.RAM.First.Affine.Chart
open scoped Classical

open LabelScheme

private theorem iff_num {α : Type} {Γ : Context α} {P Q : α → Prop}
    (hp : Num Γ (fun i => bit (P i))) (hq : Num Γ (fun i => bit (Q i))) :
    Num Γ (fun i => bit (P i ↔ Q i)) := by
  apply (bit_eq_num hp hq).congr
  intro i
  by_cases x : P i <;> by_cases y : Q i <;> simp [bit,x,y]

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)
    [∀ i, Nontrivial (M i).V]

variable (hd : ∀ i, 5 ≤ d i) (nd : Num Γ d)
    (hw : Num Γ (fun i => GI.Enumeration.workScale (d i))) (main : ∀ _ : α, GI.CFSG.Factors)

include h hd nd hw

variable (g : ∀ i, (M i).G) (hg : Scan.Table Γ (fun i => u i (g i)))
    (r s : ∀ i, Fin ((C i).jointRows (main i)).length)
    (hr : Num Γ (fun i => (r i).val)) (hs : Num Γ (fun i => (s i).val))

include hg hr hs

variable (a : ∀ i, (C i).activeSlots) (ha : Spectral.At Γ (fun i => (C i).activeRows) a)

include ha

theorem comparePoint (hl : ∀ i, (C i).needsLetters (a i))
    (b : ∀ i, (C i).activeSlots) (hb : Spectral.At Γ (fun i => (C i).activeRows) b)
    (he : ∀ i, (C i).activePerm (g i) (a i) = b i)
    (hl' : ∀ i, (C i).needsLetters (b i)) (j : α → Fin 4) (hj : Num Γ (fun i => (j i).val))
    (v : ∀ i, (C i).lettersOf (b i) (main i) (hl' i)) (hv : Num Γ (fun i => (v i).val)) :
    Num Γ (fun i => bit
      (v i ∈ ((C i).atRow (main i) (r i)).sets (b i) (hl' i) (j i) ↔
        (C i).letterMove (main i) (g i) (a i) (b i) (he i) (hl i) (hl' i) (v i) ∈
          ((C i).atRow (main i) (s i)).sets (a i) (hl i) (j i))) := by
  have ht := h.letterMove a ha nd hw main hl g hg b hb he hl' v hv
  exact iff_num (h.retained hd nd hw main r hr b hb hl' j hj v hv)
    (h.retained hd nd hw main s hs a ha hl j hj _ ht)

theorem compareRetained (hl : ∀ i, (C i).needsLetters (a i))
    (b : ∀ i, (C i).activeSlots) (hb : Spectral.At Γ (fun i => (C i).activeRows) b)
    (he : ∀ i, (C i).activePerm (g i) (a i) = b i)
    (hl' : ∀ i, (C i).needsLetters (b i)) (j : α → Fin 4) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => bit (∀ v : (C i).lettersOf (b i) (main i) (hl' i),
      v ∈ ((C i).atRow (main i) (r i)).sets (b i) (hl' i) (j i) ↔
        (C i).letterMove (main i) (g i) (a i) (b i) (he i) (hl i) (hl' i) v ∈
          ((C i).atRow (main i) (s i)).sets (a i) (hl i) (j i))) := by
  let k := fun i => (C i).letterCount (b i) (main i) (hl' i)
  apply bit_forall (h.letterCount b hb nd hw main hl')
  exact (h.liftFin k).comparePoint (fun z => hd z.1) (nd.liftFin k) (hw.liftFin k)
    (fun z => main z.1) (fun z => g z.1) (hg.liftFin k) (fun z => r z.1) (fun z => s z.1)
    (hr.liftFin k) (hs.liftFin k) (fun z => a z.1) (ha.liftFin k) (fun z => hl z.1)
    (fun z => b z.1) (hb.liftFin k) (fun z => he z.1) (fun z => hl' z.1)
    (fun z => j z.1) (hj.liftFin k) Sigma.snd (Num.finIndex Γ k)

theorem compareRecognized (hl : ∀ i, (C i).needsLetters (a i)) :
    Num Γ (fun i => bit ((C i).activeTestAt (main i) (r i) (s i) (g i) (a i))) := by
  let b := fun i => (C i).activePerm (g i) (a i)
  let hl' := fun i => ((C i).needsLetters_stable (a i) (g i)).mpr (hl i)
  let k := fun _ : α => 4
  have hb := h.activePerm a ha g hg
  have ht := (h.liftFin k).compareRetained (fun z => hd z.1) (nd.liftFin k) (hw.liftFin k)
    (fun z => main z.1) (fun z => g z.1) (hg.liftFin k) (fun z => r z.1) (fun z => s z.1)
    (hr.liftFin k) (hs.liftFin k) (fun z => a z.1) (ha.liftFin k) (fun z => hl z.1)
    (fun z => b z.1) (hb.liftFin k) (fun _ => rfl) (fun z => hl' z.1)
    Sigma.snd (Num.finIndex Γ k)
  let q := fun i (j : Fin 4) => ∀ v : (C i).lettersOf (b i) (main i) (hl' i),
    v ∈ ((C i).atRow (main i) (r i)).sets (b i) (hl' i) j ↔
      (C i).letterMove (main i) (g i) (a i) (b i) rfl (hl i) (hl' i) v ∈
        ((C i).atRow (main i) (s i)).sets (a i) (hl i) j
  apply (bit_forall (q := q) (Num.const _ 4) ht).congr
  intro i
  exact congrArg bit (propext ⟨fun u _ => u,fun u => u (hl i)⟩)

theorem compareActive :
    Num Γ (fun i => bit ((C i).activeTestAt (main i) (r i) (s i) (g i) (a i))) := by
  let P := fun i => (C i).needsLetters (a i)
  apply Axes.branch (P := P) (h.activeLetters a ha nd hw)
  · let e := @Subtype.val α P
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    exact (h.weaken inc).compareRecognized (fun z => hd (e z)) (nd.reindex e) (hw.reindex e)
      (fun z => main (e z)) (fun z => g (e z)) (Word.reindex hg e)
      (fun z => r (e z)) (fun z => s (e z)) (hr.reindex e) (hs.reindex e)
      (fun z => a (e z)) (ha.weaken inc) (fun z => z.property)
  · apply (Num.const _ 1).congr
    intro z
    exact (bit_true (fun ht => (z.property ht).elim)).symm

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

end
