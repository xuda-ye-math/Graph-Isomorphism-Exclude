module

public import GIMachine.First.Labels.Transform
public import GIMachine.First.Atom.Strip.Iterate
public import GIMachine.First.Restrict.Keep

@[expose] public section

/-!
# Counted lists of variable-length records

A length precedes each word. Reading entry i skips i complete records,
and the current suffix is never longer than the input payload.
-/

namespace GIE.Wire

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Labels

def records {β : Type} (f : β → Bits) (l : List β) : Bits :=
  Codec.nat.put l.length ++ l.flatMap (frame ∘ f)

theorem records_length {β : Type} (f : β → Bits) (l : List β) :
    (records f l).length = l.length + 1 + (l.map fun x => 2 * (f x).length + 1).sum := by
  simp only [records, List.length_append, Codec.nat_length, List.length_flatMap,
    Function.comp_def, frame_length]

variable {α : Type} {β : α → Type} {Γ : Context α}
  {f : (a : α) → β a → Bits} {l : (a : α) → List (β a)}

def Records (Γ : Context α) (f : (a : α) → β a → Bits) (l : (a : α) → List (β a)) :=
  Word Γ (fun a => records (f a) (l a))

namespace Records

theorem count (h : Records Γ f l) : Num Γ (fun a => (l a).length) :=
  (readNat h).1

theorem liftFin (h : Records Γ f l) (k : α → ℕ) :
    Records (Γ.bindFin k) (fun z => f z.1) (fun z => l z.1) :=
  Word.liftFin h k

theorem build (hn : Num Γ (fun a => (l a).length))
    (hf : Word (Γ.bindFin (fun a => (l a).length)) (fun z => f z.1 ((l z.1).get z.2))) :
    Records Γ f l :=
  hn.put.append (Restrict.flatMap_word (l := l) (f := fun a => frame ∘ f a) hn
    (hf.length.put.append hf))

theorem get (h : Records Γ f l) {i : ∀ a, Fin (l a).length}
    (hi : Num Γ (fun a => (i a).val)) : Word Γ (fun a => f a ((l a).get (i a))) := by
  let v := fun a k => ((l a).drop k).flatMap (frame ∘ f a)
  have split (a : α) (k : ℕ) (hk : k < (l a).length) :
      v a k = pair (f a ((l a).get ⟨k,hk⟩)) (v a (k+1)) := by
    unfold v
    rw [List.drop_eq_getElem_cons hk, List.flatMap_cons]
    rfl
  have raw : Word Γ (fun a => (l a).flatMap (frame ∘ f a)) := (readNat h).2
  have initial : Word Γ (fun a => v a 0) :=
    raw.congr fun a => by simp only [v, List.drop_zero]
  have out : Word Γ (fun a => v a (i a).val) := by
    refine Word.iterateFin (v := v) initial hi ?_ raw.length ?_
    · let Δ := (Γ.bindFin (fun a => (i a).val)).adjoin (fun z => v z.1 z.2.val)
      have old : Word Δ (fun z => v z.1 z.2.val) := Word.input Δ none
      exact (readPair (old.congr fun z => split z.1 z.2.val
        (lt_trans z.2.isLt (i z.1).isLt))).2
    · intro a j _
      exact ((List.drop_sublist j (l a)).flatMap _).length_le
  exact (readPair (out.congr fun a => split a (i a).val (i a).isLt)).1

theorem entries (h : Records Γ f l) :
    Word (Γ.bindFin (fun a => (l a).length)) (fun z => f z.1 ((l z.1).get z.2)) :=
  (h.liftFin (fun a => (l a).length)).get (i := fun z => z.2) (Num.finIndex Γ (fun a => (l a).length))

end Records
end GIE.Wire
