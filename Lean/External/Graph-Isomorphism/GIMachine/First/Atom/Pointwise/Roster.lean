module

public import GIMachine.First.Atom.Pointwise.Select
public import GIMachine.First.Atom.Pointwise.Points
public import GIMachine.First.Atom.Pointwise.Joined
public import GITheory.Graph.Filter

@[expose] public section

/-!
# Numbering prefixes and tails of a pointwise stabilizer base

A partition contributes every numbered block in order. A stable subset
contributes just the marked points, in their original relative order.
Both bases then continue with the full original domain.
-/

namespace GI.RAM.First.Atom.Pointwise

open Formula

variable {α : Type} {Γ : Context α}

theorem ordered {X : α → Type} {n : α → ℕ} (xs : ∀ a, List (X a))
    (e : ∀ a, X a ≃ Fin (n a))
    (he : ∀ a, (xs a).map (e a) = List.finRange (n a))
    (hn : Num Γ n) {k : α → ℕ} (hk : Num Γ k) :
    Word Γ (fun a => Codec.nat.list.put ((xs a).map fun x => k a + (e a x).val)) := by
  apply (Word.vector hn (f := fun a i => k a + i.val)
    ((hk.liftFin n).add (Num.finIndex Γ n))).congr
  intro a
  change Codec.nat.list.put (List.ofFn (fun i : Fin (n a) => k a + i.val)) = _
  rw [List.ofFn_eq_map, ← he, List.map_map]
  rfl

variable (v : α → View)

theorem all_points (hn : Num Γ (fun a => (v a).n)) :
    Word Γ (fun a => Codec.nat.list.put ((v a).D.points.map fun x => ((v a).e x).val)) := by
  apply (ordered (fun a => (v a).D.points) (fun a => (v a).e)
    (fun a => (v a).order) hn (Num.const _ 0)).congr
  intro a
  simp only [Nat.zero_add]

theorem marked (p : ∀ a, (v a).X → Prop) [∀ a, DecidablePred (p a)]
    (hn : Num Γ (fun a => (v a).n))
    (hp : Word Γ (fun a => fields ((v a).D.points.map fun x => GI.Graph.bit (p a x)))) :
    Word Γ (fun a => Codec.nat.list.put (((v a).D.points.filter (fun x => decide (p a x))).map
      fun x => ((v a).e x).val)) := by
  let l := fun a => (v a).D.points
  let k := fun a => (l a).length
  have h := all_points v hn
  have hi := Num.finIndex Γ k
  have bit := (hp.liftFin k).field hi
  have hx := get_num (fun z : Σ a, Fin (k a) => v z.1) (fun z => l z.1)
    Sigma.snd (h.liftFin k) hi
  apply (select (l := l) (fun a x => decide (p a x))
    (fun a x => Codec.nat.put ((v a).e x).val) (count_num v l h)
    (bit.congr ?_) hx.put).congr
  · intro a
    change _ = Codec.nat.put (List.map _ _).length ++ (List.map _ _).flatMap Codec.nat.put
    rw [List.length_map, List.flatMap_map]
  · intro z
    rw [field_fields _ _ (by rw [List.length_map]; exact z.2.isLt), List.getElem_map]
    simp only [GI.Graph.bit, decide_eq_true_eq]
    split <;> split <;> first | rfl | contradiction

section Joined

variable {Y : α → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
    (σ : ∀ a, RightAction (v a).G (Y a)) {m : α → ℕ}
    (e : ∀ a, Y a ≃ Fin (m a))

theorem original_points (hn : Num Γ (fun a => (v a).n)) :
    Word Γ (fun a => Codec.nat.list.put (((v a).D.points.map Sum.inl).map fun x =>
      ((joined (v a) (σ a) (e a)).e x).val)) := by
  apply (all_points v hn).congr
  intro a
  rw [List.map_map]
  apply congrArg Codec.nat.list.put
  exact List.map_congr_left fun x _ => (congrArg Fin.val (number_left (v a) (σ a) (e a) x)).symm

theorem other_points (ys : ∀ a, List (Y a))
    (hy : ∀ a, (ys a).map (e a) = List.finRange (m a))
    (hn : Num Γ (fun a => (v a).n)) (hm : Num Γ m) :
    Word Γ (fun a => Codec.nat.list.put (((ys a).map Sum.inr).map fun y =>
      ((joined (v a) (σ a) (e a)).e y).val)) := by
  apply (ordered ys e hy hm hn).congr
  intro a
  rw [List.map_map]
  apply congrArg Codec.nat.list.put
  exact List.map_congr_left fun y _ => (congrArg Fin.val (number_right (v a) (σ a) (e a) y)).symm

end Joined
end GI.RAM.First.Atom.Pointwise
