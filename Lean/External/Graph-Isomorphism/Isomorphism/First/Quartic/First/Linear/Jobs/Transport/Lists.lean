module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Transport.Cursor
public import GIMachine.First.Restrict.Keep

@[expose] public section

/-!
# Projecting a column of a counted list

The list may contain variable-length rows with different lengths. A
bounded cursor finds a row by its ordinal position. A projection uses
this position again when packing the output, preserving duplicates and
the original order.
-/

namespace GI.Quartic.Large.Linear.Jobs.Transport.Cursor

open GI.RAM.Formula GI.RAM.First.Restrict

private theorem entry {X Y : Type} {c : Codec Y} {r : Cursor}
    (h : r.Accepts c) (l : List X) (f : X → Y) (i : Fin l.length) :
    let w := vectorSuffix r.skip (c.list.put (l.map f)) i.val
    before w (r.skip w) = c.put (f (l.get i)) := by
  have ht := Skips.record h (f ∘ l.get) [] i
  rw [List.append_nil] at ht
  change (let w := vectorSuffix r.skip (c.list.put (List.ofFn (f ∘ l.get))) i.val
    before w (r.skip w)) = _ at ht
  rw [← List.map_ofFn,List.ofFn_get] at ht
  exact ht

variable {α : Type} {Γ : Context α} {X Y : α → Type}
    {c : ∀ a, Codec (Y a)} {r : Cursor}

theorem count (l : ∀ a, List (X a)) (f : ∀ a, X a → Y a)
    (h : Word Γ (fun a => (c a).list.put ((l a).map (f a)))) :
    Num Γ (fun a => (l a).length) := by
  apply h.headField.congr
  intro a
  exact (field_zero _ _).trans (List.length_map (f a))

theorem entries (l : ∀ a, List (X a)) (f : ∀ a, X a → Y a)
    (hr : ∀ a, r.Accepts (c a))
    (h : Word Γ (fun a => (c a).list.put ((l a).map (f a)))) :
    Word (Γ.bindFin (fun a => (l a).length))
      (fun z => (c z.1).put (f z.1 ((l z.1).get z.2))) := by
  let n := fun a => (l a).length
  have hw := r.many (h.liftFin n) (Num.finIndex Γ n)
  exact (before_word hw (r.word hw)).congr fun z => entry (hr z.1) (l z.1) (f z.1) z.2

theorem pack (l : ∀ a, List (X a)) (f : ∀ a, X a → Y a)
    (hn : Num Γ (fun a => (l a).length))
    (hw : Word (Γ.bindFin (fun a => (l a).length))
      (fun z => (c z.1).put (f z.1 ((l z.1).get z.2)))) :
    Word Γ (fun a => (c a).list.put ((l a).map (f a))) := by
  have body := flatMap_word (l := l) (f := fun a x => (c a).put (f a x)) hn hw
  apply (hn.put.append body).congr
  intro a
  simp only [Codec.list,List.length_map,List.flatMap_map]

end GI.Quartic.Large.Linear.Jobs.Transport.Cursor
