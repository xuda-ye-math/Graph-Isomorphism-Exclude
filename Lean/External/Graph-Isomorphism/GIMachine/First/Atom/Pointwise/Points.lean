module

public import GIMachine.First.Atom.View
public import GIMachine.First.Restrict.Distinct

@[expose] public section

/-!
# Counted point lists in a numbered view

Prefix selection truncates indices past the end. The two slices preserve
the original order and can contain repeated points.
-/

namespace GI.RAM.First.Atom.Pointwise

open Formula

variable {α : Type} {Γ : Context α}

theorem payload {xs : α → List ℕ} (hx : Word Γ (fun a => Codec.nat.list.put (xs a))) :
    Word Γ (fun a => fields (xs a)) :=
  (hx.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)

theorem split_word {xs : α → List ℕ} {i : α → ℕ}
    (hx : Word Γ (fun a => Codec.nat.list.put (xs a))) (hi : Num Γ i) :
    Word Γ (fun a => Codec.nat.list.put ((xs a).take (i a))) ∧
    Word Γ (fun a => Codec.nat.list.put ((xs a).drop (i a))) := by
  have hn := Restrict.count_num hx
  have hl : Num Γ (fun a => ((xs a).take (i a)).length) :=
    (hi.iteLe hn hi hn).congr (fun _ => by rw [List.length_take, Nat.min_def])
  have hr : Num Γ (fun a => ((xs a).drop (i a)).length) :=
    (hn.sub hi).congr (fun _ => List.length_drop.symm)
  have data : Word Γ (fun a => fields ((xs a).take (i a)) ++ fields ((xs a).drop (i a))) :=
    (payload hx).congr (fun _ => by rw [fields, fields, fields, ← List.flatMap_append,
      List.take_append_drop])
  have last : Word Γ (fun a => fields ((xs a).drop (i a))) := by
    apply (data.afterFields hl).congr
    intro a
    exact Restrict.after_unary _ _ 0
  exact ⟨hl.put.append ((Restrict.before_word data last).congr
    (fun _ => Restrict.before_append _ _)), hr.put.append last⟩

theorem concat {xs ys : α → List ℕ} (hx : Word Γ (fun a => Codec.nat.list.put (xs a)))
    (hy : Word Γ (fun a => Codec.nat.list.put (ys a))) :
    Word Γ (fun a => Codec.nat.list.put (xs a ++ ys a)) := by
  have len := (Restrict.count_num hx).add (Restrict.count_num hy)
  apply (len.put.append ((payload hx).append (payload hy))).congr
  intro a
  change _ = Codec.nat.put (xs a ++ ys a).length ++ (xs a ++ ys a).flatMap Codec.nat.put
  rw [List.length_append, List.flatMap_append]
  rfl

variable (v : α → View) (xs : ∀ a, List (v a).X)

theorem count_num
    (hx : Word Γ (fun a => Codec.nat.list.put ((xs a).map fun x => ((v a).e x).val))) :
    Num Γ (fun a => (xs a).length) :=
  (Restrict.count_num hx).congr (fun _ => List.length_map _)

theorem get_num (i : ∀ a, Fin (xs a).length)
    (hx : Word Γ (fun a => Codec.nat.list.put ((xs a).map fun x => ((v a).e x).val)))
    (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => ((v a).e ((xs a).get (i a))).val) := by
  apply ((payload hx).field hi).congr
  intro a
  rw [field_fields _ _ (by rw [List.length_map]; exact (i a).isLt), List.getElem_map]
  rfl

theorem take_word (i : α → ℕ)
    (hx : Word Γ (fun a => Codec.nat.list.put ((xs a).map fun x => ((v a).e x).val)))
    (hi : Num Γ i) :
    Word Γ (fun a => Codec.nat.list.put (((xs a).take (i a)).map fun x => ((v a).e x).val)) :=
  (split_word hx hi).1.congr (fun _ => by rw [List.map_take])

theorem drop_word (i : α → ℕ)
    (hx : Word Γ (fun a => Codec.nat.list.put ((xs a).map fun x => ((v a).e x).val)))
    (hi : Num Γ i) :
    Word Γ (fun a => Codec.nat.list.put (((xs a).drop (i a)).map fun x => ((v a).e x).val)) :=
  (split_word hx hi).2.congr (fun _ => by rw [List.map_drop])

end GI.RAM.First.Atom.Pointwise
