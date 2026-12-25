module

public import Isomorphism.First.Quartic.Ordinary.Layers.Script

@[expose] public section

/-!
# Composition of interrupted and completed stages

The first stage either exposes a request immediately or returns one
framed value followed by unused answers. Only in the latter case
does the continuation receive the first stage's value.
-/

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common GI.RAM.First.Image

namespace Plays

variable {α β : Type} {Γ : Formula.Context α} {l r : α → Script} {u v : α → Bits}

theorem reindex (h : Plays Γ l u) (f : β → α) :
    Plays (Γ.reindex f) (fun i => l (f i)) (fun i => u (f i)) :=
  by
    intro γ g w y b hserved hw
    exact h (f ∘ g) hserved hw

theorem congr (h : Plays Γ l u) (hl : ∀ i, l i = r i) (hu : ∀ i, u i = v i) :
    Plays Γ r v := by
  rw [← funext hl,← funext hu]
  exact h

private theorem done_eq {w v : Bits} {b : Bool} (h : Served [] w b v) (a : Bits) :
    false :: (Driver.frame a ++ w) = report a b v := by
  cases h
  rfl

theorem done (h : Word Γ u) : Plays Γ (fun _ => []) u := by
  intro β f w y b issued tape
  exact ((Word.bit _ false).append ((Fields.frame_word (h.reindex f)).append tape)).congr
    fun i => done_eq (issued i) _

private theorem one_eq {q a w v : Bits} {b : Bool} (h : Served [(q,a)] w b v) :
    (if w = [] then true :: q else false :: w) = report a b v := by
  cases h with
  | ask => rfl
  | read _ _ g =>
    cases g
    have he : Driver.frame a ++ v ≠ [] := by
      intro h
      have e := congrArg List.length h
      rw [List.length_append,Driver.frame_length,List.length_nil] at e
      omega
    rw [ite_eq_right he]
    rfl

theorem ask (q : Word Γ u) (v : α → Bits) : Plays Γ (fun i => [(u i,v i)]) v := by
  intro β f w y b issued tape
  exact (tape.iteEmpty ((Word.bit _ true).append (q.reindex f))
    ((Word.bit _ false).append tape)).congr (fun i => one_eq (issued i))

theorem cases {P : α → Prop} (hp : Num Γ (fun i => bit (P i)))
    (yes : Plays (Γ.reindex (@Subtype.val α P)) (fun i => l i.val) (fun i => u i.val))
    (no : Plays (Γ.reindex (@Subtype.val α (fun i => ¬P i))) (fun i => l i.val)
      (fun i => u i.val)) : Plays Γ l u := by
  intro β f w y b issued tape
  apply cases_word (hp.reindex f)
  · let g := @Subtype.val β (fun i => P (f i))
    exact yes (fun i : {i // P (f i)} => ⟨f i.val,i.property⟩)
      (w := w ∘ g) (v := y ∘ g) (b := b ∘ g) (fun i => issued (g i)) (tape.reindex g)
  · let g := @Subtype.val β (fun i => ¬P (f i))
    exact no (fun i : {i // ¬P (f i)} => ⟨f i.val,i.property⟩)
      (w := w ∘ g) (v := y ∘ g) (b := b ∘ g) (fun i => issued (g i)) (tape.reindex g)

private theorem success {q y : α → Bits} {c : α → Bool}
    (h : Word Γ (fun i => report (q i) (c i) (y i))) :
    Num Γ (fun i => bit (c i = true)) := by
  apply (h.iteTop (Word.const _ []) (Word.bit _ true)).length.congr
  intro i
  cases hc : c i
  · exact (bit_false (by decide : ¬false = true)).symm
  · exact (bit_true (by decide : true = true)).symm

theorem bind (first : Plays Γ l u)
    (next : ∀ {β : Type} (f : β → α), Word (Γ.reindex f) (fun i => u (f i)) →
      Plays (Γ.reindex f) (fun i => r (f i)) (fun i => v (f i))) :
    Plays Γ (fun i => l i ++ r i) v := by
  intro β f w y b issued tape
  choose c z seen rest blocked using fun i => (issued i).split
  have initial := first f seen tape
  apply cases_word (success initial)
  · let g := @Subtype.val β (fun i => c i = true)
    have recvd : Word ((Γ.reindex f).reindex g)
        (fun i => Driver.frame (u (f (g i))) ++ z (g i)) := by
      apply ((initial.reindex g).drop (Num.const _ 1)).congr
      intro i
      change (report _ (c (g i)) _).drop 1 = _
      rw [i.property]
      rfl
    obtain ⟨hu,ht⟩ := Fields.split recvd
    exact next (f ∘ g) hu id (fun i => rest (g i) i.property) ht
  · let g := @Subtype.val β (fun i => ¬c i = true)
    apply (initial.reindex g).congr
    intro i
    have hc : c (g i) = false := Bool.eq_false_iff.mpr i.property
    obtain ⟨hb,hz⟩ := blocked (g i) hc
    change report _ (c (g i)) (z (g i)) = report _ (b (g i)) _
    rw [hc,hb,hz]
    rfl

theorem finish (h : Plays Γ l u)
    (last : ∀ {β : Type} (f : β → α), Word (Γ.reindex f) (fun i => u (f i)) →
      Word (Γ.reindex f) (fun i => v (f i))) : Plays Γ l v :=
  congr (bind h (r := fun _ => []) (v := v) (fun f hu => done (last f hu)))
    (fun _ => List.append_nil _) (fun _ => rfl)

end Plays

end GI.Quartic.OrdinaryRAM.Regular.Layers
