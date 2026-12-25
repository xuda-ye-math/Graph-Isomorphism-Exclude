module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Transport.Lists

@[expose] public section

/-!
# Selecting a record at a computed position

The records have variable lengths. A caller provides the position in the
stored order, never a table of offsets. The second lemma uses the first
occurrence of a given label and needs no distinctness assumption.
-/

namespace GI.Quartic.Large.Linear.Jobs.Transport.Cursor

open GI.RAM.Formula

variable {α : Type} {Γ : Context α} {X Y : α → Type}
    {c : ∀ a, Codec (Y a)} {r : Cursor}
    (l : ∀ a, List (X a)) (f : ∀ a, X a → Y a)
    (hr : ∀ a, r.Accepts (c a))
    (h : Word Γ (fun a => (c a).list.put ((l a).map (f a))))

include hr h

theorem lookup {i : ∀ a, Fin (l a).length} (hi : Num Γ (fun a => (i a).val)) :
    Word Γ (fun a => (c a).put (f a ((l a).get (i a)))) := by
  apply (hi.add (Num.const Γ 1)).ones.letWord
  apply (entries l f hr h).pull (fun a => ⟨a,i a⟩) id
  rintro (_ | j) a <;> rfl

theorem atLabel [∀ a, DecidableEq (X a)] (x : ∀ a, X a) (hx : ∀ a, x a ∈ l a)
    (hi : Num Γ (fun a => (l a).idxOf (x a))) :
    Word Γ (fun a => (c a).put (f a (x a))) := by
  let i := fun a => (⟨_,List.idxOf_lt_length_of_mem (hx a)⟩ : Fin (l a).length)
  apply (lookup l f hr h (i := i) hi).congr
  intro a
  exact congrArg (fun y => (c a).put (f a y)) (List.getElem_idxOf (List.idxOf_lt_length_of_mem (hx a)))

end GI.Quartic.Large.Linear.Jobs.Transport.Cursor
