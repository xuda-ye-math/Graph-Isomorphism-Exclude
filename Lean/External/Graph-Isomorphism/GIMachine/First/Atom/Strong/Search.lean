module

public import GIMachine.First.Atom.Probe.Lists

@[expose] public section

/-!
# Ordered searches for optional residuals

Each candidate produces zero or one visible permutation. Flattening
these short lists and retaining the first entry gives exactly the
first present witness, including the case of an empty search.
-/

namespace GI.RAM.First.Atom.Strong

open Formula Image
open GI.Faithful (Perm)

theorem head_findSome {A B C : Type} (f : A → Option B) (e : B → C) (l : List A) :
    (l.flatMap fun x => (f x).toList.map e).head?.toList =
      (l.findSome? f).toList.map e := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.findSome?_cons]
    cases f x with
    | none => exact ih
    | some => rfl

variable {α : Type} {Γ : Context α} {m n : α → ℕ}

theorem collectFin (f : ∀ a, Fin (m a) → List (Perm (n a))) (hm : Num Γ m)
    (hf : PermList (Γ.bindFin m) (fun z => f z.1 z.2)) :
    PermList Γ (fun a => (List.finRange (m a)).flatMap (f a)) := by
  apply PermList.build
  · apply (Num.sumFin hm (f := fun a i => (f a i).length) hf.count).congr
    intro a
    rw [List.length_flatMap, ← Fin.sum_ofFn, List.finRange, List.map_ofFn]
    rfl
  apply (Word.tabulateFin hm (f := fun a i =>
    (f a i).flatMap (Codec.permutation (n a)).put) hf.data).congr
  intro a
  rw [List.flatMap_assoc, List.flatMap_def, List.finRange, List.map_ofFn]
  rfl

variable (v : α → View)

theorem searchFin (f : ∀ a, Fin (m a) → Option (v a).G)
    (hn : Num Γ (fun a => (v a).n)) (hm : Num Γ m)
    (hf : PermList (Γ.bindFin m) (fun z => (f z.1 z.2).toList.map (v z.1).act)) :
    PermList Γ (fun a => ((List.finRange (m a)).findSome? (f a)).toList.map (v a).act) := by
  have all := collectFin (fun a i => (f a i).toList.map (v a).act) hm hf
  exact Word.congr (Probe.first all hn) (fun a =>
    congrArg (Codec.permutation _).list.put (head_findSome (f a) (v a).act _))

theorem search {B : α → Type} (l : ∀ a, List (B a))
    (f : ∀ a, B a → Option (v a).G) (hn : Num Γ (fun a => (v a).n))
    (hl : Num Γ (fun a => (l a).length))
    (hf : PermList (Γ.bindFin fun a => (l a).length)
      (fun z => (f z.1 ((l z.1).get z.2)).toList.map (v z.1).act)) :
    PermList Γ (fun a => ((l a).findSome? (f a)).toList.map (v a).act) := by
  have all := Probe.collect (l := l) (fun a i => (f a i).toList.map (v a).act) hl hf
  exact Word.congr (Probe.first all hn) (fun a =>
    congrArg (Codec.permutation _).list.put (head_findSome (f a) (v a).act _))

end GI.RAM.First.Atom.Strong

