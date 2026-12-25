module

public import GIMachine.First.Atom.Grow.Closure
public import GIMachine.First.Atom.Number
public import GIMachine.First.Restrict.Keep
public import GITheory.Graph.Filter

@[expose] public section

/-!
# Tests and point masks for the atom search

The given numbering puts the two initial points at indices zero and one.
A block can then be selected by comparing its quotient label at each
point with the label at the distinguished point.
-/

noncomputable section

namespace GI.RAM.First.Atom.Grow

open Formula

variable {α : Type} {Γ : Context α} (v : α → View)

theorem trivial (s : ∀ a, List (v a).G) (hn : Num Γ (fun a => (v a).n))
    (hs : Image.PermList Γ (fun a => (s a).map (v a).act)) :
    Num Γ (fun a => GI.Graph.bit (GI.Service.trivial (s a))) := by
  apply (isTrivial hs hn).congr
  intro a
  rw [trivial_map (v a).act (v a).faithful]
  rfl

private theorem ordered (w : View) [Nontrivial w.X] :
    ∃ ys, w.D.points = w.D.first :: (w.D.other w.D.first).val :: ys := by
  have hh : (w.D.points.find? fun y => decide (w.D.first ≠ y)) =
      some (w.D.other w.D.first).val := (Option.some_get _).symm
  have hl : 1 < w.D.points.length := by rw [w.D.length]; exact Fintype.one_lt_card
  have he : w.D.points = w.D.first :: w.D.points.tail := (List.cons_head_tail _).symm
  cases h : w.D.points.tail with
  | nil =>
    rw [h] at he
    rw [he] at hl
    simp at hl
  | cons y ys =>
    rw [h] at he
    have nd := w.D.nodup
    rw [he] at nd
    have ne : w.D.first ≠ y := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
    rw [he] at hh
    simp [ne] at hh
    exact ⟨ys, by rw [← hh]; exact he⟩

theorem first [∀ a, Nontrivial (v a).X] :
    Num Γ (fun a => ((v a).e (v a).D.first).val) := by
  apply (Num.const Γ 0).congr
  intro a
  rw [View.index, (ordered (v a)).choose_spec, List.idxOf_cons_eq _ rfl]

theorem other [∀ a, Nontrivial (v a).X] :
    Num Γ (fun a => ((v a).e ((v a).D.other (v a).D.first).val).val) := by
  apply (Num.const Γ 1).congr
  intro a
  rw [View.index, (ordered (v a)).choose_spec,
    List.idxOf_cons_ne _ ((v a).D.other (v a).D.first).property,
    List.idxOf_cons_eq _ rfl]

private theorem compare {x y : α → ℕ} {p : α → Prop}
    (hx : Num Γ x) (hy : Num Γ y) (h : ∀ a, x a = y a ↔ p a) :
    Num Γ (fun a => GI.Graph.bit (p a)) := by
  apply (hx.iteEq hy (Num.const Γ 1) (Num.const Γ 0)).congr
  intro a
  by_cases e : x a = y a
  · simp [GI.Graph.bit, e, (h a).mp e]
  simp [GI.Graph.bit, e, mt (h a).mpr e]

private theorem count (hn : Num Γ (fun a => (v a).n)) :
    Num Γ (fun a => (v a).D.points.length) :=
  hn.congr fun a => ((v a).D.length.trans (v a).size).symm

private theorem lookup (f : ∀ a, (v a).X → ℕ)
    (hf : Word Γ (fun a => fields ((v a).D.points.map (f a)))) :
    Num (Γ.bindFin fun a => (v a).D.points.length)
      (fun z => f z.1 ((v z.1).D.points.get z.2)) := by
  let k := fun a => (v a).D.points.length
  apply ((hf.liftFin k).field (Num.finIndex Γ k)).congr
  intro z
  rw [field_fields _ _ (by rw [List.length_map]; exact z.2.isLt), List.getElem_map]
  rfl

theorem equal (x : ∀ a, (v a).X) (hn : Num Γ (fun a => (v a).n))
    (hx : Num Γ (fun a => ((v a).e (x a)).val)) :
    Word Γ (fun a => fields ((v a).D.points.map fun y => GI.Graph.bit (y = x a))) := by
  let k := fun a => (v a).D.points.length
  apply Restrict.map_fields_word (l := fun a => (v a).D.points)
    (f := fun a y => GI.Graph.bit (y = x a)) (count v hn)
  apply compare (Num.finIndex Γ k) (hx.liftFin k)
  intro z
  rw [View.index, ← List.get_idxOf (v z.1).D.nodup z.2,
    List.idxOf_inj ((v z.1).D.covers _)]

theorem block (P : ∀ a, GI.Service.Partition (v a).D) (x : ∀ a, (v a).X)
    (hn : Num Γ (fun a => (v a).n)) (hx : Num Γ (fun a => ((v a).e (x a)).val))
    (hp : Word Γ (fun a => fields ((v a).D.points.map fun y =>
      (P a).points.idxOf (Quotient.mk (P a).r y)))) :
    Word Γ (fun a => fields ((v a).D.points.map fun y => GI.Graph.bit ((P a).r (x a) y))) := by
  let k := fun a => (v a).D.points.length
  let f := fun a y => (P a).points.idxOf (Quotient.mk (P a).r y)
  have hx' : Num Γ (fun a => f a (x a)) := by
    apply (hp.field hx).congr
    intro a
    have h := List.idxOf_lt_length_of_mem ((v a).D.covers (x a))
    rw [View.index, field_fields _ _ (by simpa using h), List.getElem_map,
      List.getElem_idxOf h]
  apply Restrict.map_fields_word (l := fun a => (v a).D.points)
    (f := fun a y => GI.Graph.bit ((P a).r (x a) y)) (count v hn)
  apply compare (hx'.liftFin k) (lookup v f hp)
  intro z
  dsimp only [f]
  rw [List.idxOf_inj ((P z.1).covers _), Quotient.eq]

theorem negate (p : ∀ a, (v a).X → Prop) (hn : Num Γ (fun a => (v a).n))
    (hp : Word Γ (fun a => fields ((v a).D.points.map fun y => GI.Graph.bit (p a y)))) :
    Word Γ (fun a => fields ((v a).D.points.map fun y => GI.Graph.bit (¬p a y))) := by
  apply Restrict.map_fields_word (l := fun a => (v a).D.points)
    (f := fun a y => GI.Graph.bit (¬p a y)) (count v hn)
  apply compare (lookup v (fun a y => GI.Graph.bit (p a y)) hp) (Num.const _ 0)
  intro z
  simp [GI.Graph.bit]

end GI.RAM.First.Atom.Grow
