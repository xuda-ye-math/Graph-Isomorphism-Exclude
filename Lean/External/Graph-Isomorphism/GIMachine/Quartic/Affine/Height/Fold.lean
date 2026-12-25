module

public import GIMachine.Quartic.Affine.Height.Kernel
public import GIMachine.First.Atom.Probe.Orbit
public import GIMachine.First.Atom.Strip.Iterate

@[expose] public section

/-!
# Intersecting a filtered sequence of projection kernels

Scan the full sequence once. A negative flag retains the running list
verbatim. Every positive flag computes the ordered kernel list and
compresses it immediately. A final compression is still necessary
when the accepted sequence is empty.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Height

open Formula Image GI.Faithful GI.Height.Compute GI.Vector.Affine.Search

namespace Fold

variable (v : Atom.View) (p : MapAt v → Bool)

def next (t : List v.G) (y : MapAt v) :=
  if p y then y.restrict v.D t else t

theorem exactList (l : List (MapAt v)) (t : List v.G) :
    v.D.reduce (l.foldl (next v p) t) = intersect v.D t (l.filter p) := by
  induction l generalizing t with
  | nil => rfl
  | cons y l ih =>
    rw [List.foldl_cons, List.filter_cons, next]
    split
    · exact ih (y.restrict v.D t)
    · exact ih t

theorem bound (l : List (MapAt v)) (t : List v.G) (n : ℕ) (ht : t.length ≤ n)
    (hn : v.n ^ 2 ≤ n) : (l.foldl (next v p) t).length ≤ n := by
  induction l generalizing t with
  | nil => exact ht
  | cons y l ih =>
    apply ih
    rw [next]
    split
    · exact (y.restrict_length v.D t).trans (by rw [v.size]; exact hn)
    · exact ht

end Fold

variable {α β : Type} {Γ : Context α} {Δ : Context β} {v : α → Atom.View}
    {s : ∀ a, List (v a).G} {l : ∀ a, List (MapAt (v a))}

theorem Visible.intersection (h : Visible Γ v s l)
    (hs : ∀ a, listGroup (s a) = ⊤) (hn : Num Γ (fun a => (v a).n))
    (hsrc : Shown Γ v s) (p : ∀ a, MapAt (v a) → Bool)
    (hp : Num (Γ.bindFin fun a => (l a).length)
      (fun z => bit (p z.1 ((l z.1).get z.2) = true))) (t : ∀ a, List (v a).G)
    (ht : Shown Γ v t) :
    Shown Γ v (fun a => intersect (v a).D (t a) ((l a).filter (p a))) := by
  let k := fun a => (l a).length
  let state := fun a i => ((l a).take i).foldl (Fold.next (v a) (p a)) (t a)
  let w := fun a i => (Codec.permutation (v a).n).list.put ((state a i).map (v a).act)
  let Δ := (Γ.bindFin k).adjoin (fun z => w z.1 z.2.val)
  have old : Shown Δ (fun z => v z.1) (fun z => state z.1 z.2.val) := Word.input Δ none
  have hy := h.items.pull (Δ := Δ) id some (fun _ _ => rfl)
  have n : Num Δ (fun z => (v z.1).n) := hn.pull Sigma.fst (fun j => some (some j)) (fun _ _ => rfl)
  have roots : Shown Δ (fun z => v z.1) (fun z => s z.1) :=
    Word.pull hsrc Sigma.fst (fun j => some (some j)) (fun _ _ => rfl)
  have test := hp.pull (Δ := Δ) id some (fun _ _ => rfl)
  have use := hy.restrict (fun z => hs z.1) n roots _ old
  have step : Word Δ (fun z => w z.1 (z.2.val+1)) := by
    apply (Word.iteEq test (Num.const _ 1) use old).congr
    intro z
    simp only [w, state, List.take_succ_eq_append_getElem z.2.isLt, List.foldl_append,
      List.foldl_cons, List.foldl_nil, Fold.next, List.get_eq_getElem, bit_eq, id_eq]
    split <;> rfl
  have len : Num Γ (fun a => (t a).length) := ht.count.congr fun _ => List.length_map _
  have sq := (hn.mul hn).congr (fun a => (pow_two (v a).n).symm)
  have done : Shown Γ v (fun a => state a (k a)) := by
    refine Word.iterateFin (v := w) ht h.count step (Atom.Probe.space_num hn (len.add sq)) ?_
    intro a i _
    apply Atom.Probe.list_size
    rw [List.length_map]
    exact Fold.bound _ _ _ _ _ (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  apply Word.congr (Atom.Pointwise.reduced v _ hn done)
  intro a
  simp only [state, k, List.take_length, Fold.exactList]

end GI.RAM.First.Quartic.Inflation.Affine.Height
