module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Stack.Chain

@[expose] public section

/-!
# Returning through an encoded continuation

An empty stack returns a final answer. A nonempty stack delivers the
same answer to its top word and restores the older suffix verbatim.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Stack

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelStack
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels

variable {α β : Type} {Γ : Context α} {Q : α → Type}
    {E : ∀ i, Step (Q i)} {display : ∀ i, Q i → Script}

theorem begin_word {x : α → Bits} {t : α → List Bits} (hx : Word Γ x)
    (ht : Word Γ (fun i => saved (t i))) :
    Word Γ (fun i => startAt (x i) (t i)) :=
  (Word.bit _ true).append (writePair hx ht)

theorem push_word {x y : α → Bits} {t : α → List Bits} (hx : Word Γ x)
    (hy : Word Γ y) (ht : Word Γ (fun i => saved (t i))) :
    Word Γ (fun i => advance (.call (x i) (y i)) (t i)) :=
  begin_word (t := fun i => x i :: t i) hy (writePair hx ht)

theorem unpack {x : α → Bits} {t : α → List Bits}
    (h : Word Γ (fun i => startAt (x i) (t i))) :
    Word Γ x ∧ Word Γ (fun i => saved (t i)) :=
  readPair ((h.drop (Num.const _ 1)).congr (fun _ => rfl))

theorem saved_empty (t : List Bits) : (saved t).length = 0 ↔ t = [] := by
  cases t with
  | nil => exact iff_of_true rfl rfl
  | cons k t =>
    rw [saved,pair_length]
    simp

theorem resume_word {z : α → Bits} {t : α → List Bits} (hz : Word Γ z)
    (ht : Word Γ (fun i => saved (t i))) :
    Word Γ (fun i => advance (.done (z i)) (t i)) := by
  apply cases_word (bit_isZero ht.length)
  · let e := @Subtype.val α (fun i => (saved (t i)).length = 0)
    apply ((Word.bit _ false).append (hz.reindex e)).congr
    intro i
    rw [(saved_empty _).mp i.property]
    rfl
  · let e := @Subtype.val α (fun i => ¬(saved (t i)).length = 0)
    have split (i : {i // ¬(saved (t i)).length = 0}) :
        ∃ k r, t (e i) = k :: r :=
      List.exists_cons_of_ne_nil (mt (saved_empty _).mpr i.property)
    choose k r eq using split
    have old : Word (Γ.reindex e) (fun i => pair (k i) (saved (r i))) := by
      apply (ht.reindex e).congr
      intro i
      dsimp only [Function.comp_apply]
      rw [eq i]
      rfl
    obtain ⟨head,tail⟩ := readPair old
    apply (begin_word (t := r) (writePair head (hz.reindex e)) tail).congr
    intro i
    rw [eq i]
    rfl

theorem returned {l : α → Script} {z : α → Bits} {t : α → List Bits}
    (h : Plays Γ l z) (ht : Word Γ (fun i => saved (t i))) :
    Plays Γ l (fun i => advance (.done (z i)) (t i)) :=
  h.finish (fun e hz => resume_word hz (ht.reindex e))

end GI.Quartic.TableRAM.Primitive.Labelled.Stack

