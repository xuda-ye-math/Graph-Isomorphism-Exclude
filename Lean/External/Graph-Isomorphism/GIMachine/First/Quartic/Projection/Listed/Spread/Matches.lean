module

public import GIMachine.First.Quartic.Projection.Listed.Spread.Visible
public import GIMachine.First.Quartic.LabelScheme.Roster

@[expose] public section

/-!
# Equality tests for the orbit of a subset

The first component of each pair acts on positions by the inverse
of the outer permutation. Membership in the resulting subset can
therefore be read by applying the forward permutation before looking
up one bit of the input mask.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Listed.Spread

open GI.Position Formula First First.Image First.Affine.Chart First.Quartic.LabelScheme

variable {α : Type} {Γ : Context α} {q : α → ℕ}

theorem member {I : ∀ a, Finset (Fin (q a))}
    (hI : Word Γ (fun a => mask (I a))) (j : ∀ a, Fin (q a))
    (hj : Num Γ (fun a => (j a).val)) : Num Γ (fun a => bit (j a ∈ I a)) := by
  apply (((hI.drop hj).iteTop (Word.bit Γ true) (Word.const Γ [])).length).congr
  intro a
  have h : (j a).val < (mask (I a)).length := by
    rw [mask,List.length_ofFn]
    exact (j a).isLt
  rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem h]
  simp only [mask,List.getElem_ofFn,Fin.eta,Option.getD_some,decide_eq_true_eq]
  split
  · exact (bit_true ‹_›).symm
  · exact (bit_false ‹_›).symm

private theorem same (p q : Prop) : bit p = bit q ↔ (p ↔ q) := by
  constructor
  · intro h
    rw [← bit_eq p,← bit_eq q,h]
  · intro h
    rw [h]

theorem compare (M : α → Model) (I : ∀ a, (M a).SetOfSlots)
    (hout : Visible Γ M) (hn : Num Γ (fun a => (M a).n))
    (hq : Num Γ (fun a => (M a).q)) (hI : Word Γ (fun a => mask (I a))) :
    Seed.Matches Γ (fun a => Equalizer.positions (M a).w) I (fun a => (M a).action) := by
  intro β Δ e port hp g h hg hh
  let inc : Inclusion Γ Δ e := ⟨port,hp⟩
  let k := fun b => (M (e b)).q
  have left := (Cyclic.blocks (u := fun b => (M (e b)).u) g (hn.weaken inc) hg).1
  have right := (Cyclic.blocks (u := fun b => (M (e b)).u) h (hn.weaken inc) hh).1
  have t := hout inc (fun b => (g b).1) left
  have u := hout inc (fun b => (h b).1) right
  have x := Num.finIndex Δ k
  have act := (hI.weaken inc).liftFin k
  have l := member (Γ := Δ.bindFin k) (q := fun z => k z.1) (I := fun z => I (e z.1)) act
    (fun z => ((M (e z.1)).w (g z.1).1).outer z.2)
    ((t.liftFin k).apply (j := Sigma.snd) x)
  have r := member (Γ := Δ.bindFin k) (q := fun z => k z.1) (I := fun z => I (e z.1)) act
    (fun z => ((M (e z.1)).w (h z.1).1).outer z.2)
    ((u.liftFin k).apply (j := Sigma.snd) x)
  apply (bit_forall (q := fun b j =>
    bit (((M (e b)).w (g b).1).outer j ∈ I (e b)) =
    bit (((M (e b)).w (h b).1).outer j ∈ I (e b))) (hq.weaken inc) (bit_eq_num l r)).congr
  intro b
  change _ = bit ((Batches.subsets (M (e b)).w).act (I (e b)) (g b).1 =
    (Batches.subsets (M (e b)).w).act (I (e b)) (h b).1)
  simp only [same,Finset.ext_iff,Batches.subsets_mem]

end GI.RAM.QuarticProjection.Listed.Spread
