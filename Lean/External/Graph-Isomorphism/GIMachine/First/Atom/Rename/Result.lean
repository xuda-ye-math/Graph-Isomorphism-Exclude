module

public import GIMachine.First.Atom.Rename.Quotient
public import GIMachine.First.Atom.Pointwise.Select
public import GIMachine.First.Atom.Pointwise.Points
public import GITheory.Graph.Filter

@[expose] public section

/-!
# Inducing visible actions on stable slices

We filter the parent numbers by a visible membership row. This computes
the new degree and assigns to each surviving point its original number.
The action on those numbers is read from the parent permutation table.
-/

noncomputable section

namespace GI.RAM.First.Atom.Rename

open Formula GI.Service

variable {α : Type} {Γ : Context α}

theorem survivors (v : α → View) (p : ∀ a, (v a).X → Prop) [∀ a, DecidablePred (p a)]
    (hn : Num Γ (fun a => (v a).n))
    (hp : Word Γ (fun a => fields ((v a).D.points.map fun y => GI.Graph.bit (p a y)))) :
    Word Γ (fun a => Codec.nat.list.put (((v a).D.points.filter fun x =>
      decide (p a x)).map fun x => ((v a).e x).val)) := by
  let k := fun a => (v a).D.points.length
  have hk : Num Γ k := hn.congr fun a =>
    ((View.list_size _ (v a).D.nodup (v a).D.covers).trans (v a).size).symm
  have pos : Num (Γ.bindFin k) (fun z => ((v z.1).e ((v z.1).D.points.get z.2)).val) := by
    apply (Num.finIndex Γ k).congr
    intro z
    rw [View.index, List.get_idxOf (v z.1).D.nodup]
  have mark : Num (Γ.bindFin k) (fun z =>
      if decide (p z.1 ((v z.1).D.points.get z.2)) then 1 else 0) := by
    apply ((hp.liftFin k).field (Num.finIndex Γ k)).congr
    intro z
    rw [field_fields _ _ (by rw [List.length_map]; exact z.2.isLt), List.getElem_map]
    simp [GI.Graph.bit, List.get_eq_getElem]
  have raw := Pointwise.select (l := fun a => (v a).D.points)
    (fun a x => decide (p a x)) (fun a x => Codec.nat.put (((v a).e x).val)) hk mark pos.put
  apply raw.congr
  intro a
  simp only [Codec.list, List.length_map, List.flatMap_map]

theorem slice (v : α → View) (s : ∀ a, List (v a).G)
    (p : ∀ a, (v a).X → Prop) [∀ a, DecidablePred (p a)]
    (h : ∀ a, (v a).D.Stable (p a))
    (hf : ∀ a, ∀ g, (∀ x, p a x → (v a).D.ρ.act x g = x) → g = 1)
    (hn : Num Γ (fun a => (v a).n))
    (hs : Image.PermList Γ (fun a => (s a).map (v a).act))
    (hp : Word Γ (fun a => fields ((v a).D.points.map fun y => GI.Graph.bit (p a y)))) :
    Num Γ (fun a => Fintype.card {y // p a y}) ∧
      Image.PermList Γ (fun a =>
        (s a).map (View.ofDomain ((v a).D.slice (p a) (h a) (hf a))).act) := by
  let w := fun a => View.ofDomain ((v a).D.slice (p a) (h a) (hf a))
  let c : ∀ a, (w a).X → ℕ := fun a (y : {x // p a x}) => ((v a).e y.val).val
  have encoded : Word Γ (fun a => Codec.nat.list.put ((w a).D.points.map (c a))) := by
    apply (survivors v p hn hp).congr
    intro a
    dsimp only [w, View.ofDomain, Domain.slice, c]
    rw [List.attachWith_map_val (f := fun x => ((v a).e x).val)]
  have hm : Num Γ (fun a => (w a).n) :=
    (Restrict.count_num encoded).congr (fun a => (List.length_map _).trans
      ((View.list_size _ (w a).D.nodup (w a).D.covers).trans (w a).size))
  have labels := Row.ofPoints w c (Pointwise.payload encoded)
  refine ⟨hm, lists (B := fun a => (v a).G) s (fun a => (v a).act)
    (fun a => (w a).act) hn hm hs (Row.index hn) labels ?_ ?_ ?_⟩
  · intro a i j e
    apply (w a).e.symm.injective
    apply Subtype.ext
    exact (v a).e.injective (Fin.ext e)
  · intro a j
    exact ⟨(v a).e (@Subtype.val _ (p a) ((w a).e.symm j)), rfl⟩
  · intro a g i j e
    obtain ⟨x, rfl⟩ := (w a).e.surjective j
    rw [Equiv.symm_apply_apply] at e
    have eq : i = (v a).e (@Subtype.val _ (p a) x) := Fin.ext e
    erw [eq, (v a).agrees, (w a).agrees g x, Equiv.symm_apply_apply]
    rfl

end GI.RAM.First.Atom.Rename
