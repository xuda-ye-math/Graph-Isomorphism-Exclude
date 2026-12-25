module

public import GIMachine.First.Restrict.Read
public import GIMachine.Graph.Rooted.Formula.Iterate

@[expose] public section

/-!
# Polynomial table access

Both loops maintain a suffix of the input, so their temporary words
never exceed the size of the original matrix.
-/

namespace GI.RAM.First.Restrict

open Formula Tables

variable {α : Type} {Γ : Context α} {p x i j : α → ℕ} {w : α → Bits} {t : α → Packet}

theorem degree_num (h : Word Γ (fun a => (t a).encode)) :
    Num Γ (fun a => (t a).degree) :=
  h.headField.congr (fun _ => field_zero _ _)

theorem rows_num (h : Word Γ (fun a => (t a).encode)) :
    Num Γ (fun a => (t a).rows) :=
  (h.field (Num.const _ 1)).congr (fun a => by rw [Packet.encode, field_succ, field_zero])

theorem matrix_word (h : Word Γ (fun a => (t a).encode)) :
    Word Γ (fun a => matrix (t a)) := by
  have body := h.afterFields (Num.const _ 2)
  have size := ((degree_num h).add (rows_num h)).add (Num.const _ 2)
  exact (body.afterFields ((size.mul body.headField).add (Num.const _ 1))).congr
    (fun a => matrix_eq (t a))

theorem columns_word (h : Word Γ (fun a => (t a).encode)) :
    Word Γ (fun a => columns (t a)) :=
  (before_word (h.afterFields (Num.const _ 2)) (matrix_word h)).congr (fun _ => columns_eq _)

theorem dropCell_word (hp : Num Γ p) (hw : Word Γ w) :
    Word Γ (fun a => dropCell (p a) (w a)) := by
  have ht : Word Γ (fun a => (w a).tail) :=
    (hw.drop (Num.const _ 1)).congr (fun _ => List.drop_one)
  have one := Num.const Γ 1
  exact hw.iteTop (ht.afterFields (((hp.add one).mul (ht.headField.add one)).add one)) ht

theorem iter_length {f : Bits → Bits} (h : ∀ v, (f v).length ≤ v.length) (v : Bits) (n : ℕ) :
    (f^[n] v).length ≤ v.length := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact (h _).trans ih

theorem skipCells_word (hp : Num Γ p) (hw : Word Γ w) (hi : Num Γ i) :
    Word Γ (fun a => vectorSuffix (dropCell (p a)) (w a) (i a)) := by
  let v := fun a n => (dropCell (p a))^[n] (afterFields (w a) 1)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  apply Word.iterate (v := v) (hw.afterFields (Num.const _ 1)) hi _ hw.length
  · intro a n _
    exact (iter_length (dropCell_length _) _ n).trans (afterFields_length _ _)
  · have hp' : Num Δ (fun z => p z.1) := hp.pull Prod.fst some (fun _ _ => rfl)
    exact (dropCell_word hp' (Word.input Δ none)).congr (fun _ =>
      (Function.iterate_succ_apply' ..).symm)

theorem skipRows_word (hp : Num Γ p) (hx : Num Γ x) (hw : Word Γ w) (hi : Num Γ i) :
    Word Γ (fun a => vectorSuffix (vectorSkip (dropCell (p a)) (x a)) (w a) (i a)) := by
  let v := fun a n => (vectorSkip (dropCell (p a)) (x a))^[n] (afterFields (w a) 1)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  apply Word.iterate (v := v) (hw.afterFields (Num.const _ 1)) hi _ hw.length
  · intro a n _
    have h (b : Bits) : (vectorSkip (dropCell (p a)) (x a) b).length ≤ b.length :=
      (iter_length (dropCell_length _) _ _).trans (afterFields_length _ _)
    exact (iter_length h _ n).trans (afterFields_length _ _)
  · have hp' : Num Δ (fun z => p z.1) := hp.pull Prod.fst some (fun _ _ => rfl)
    have hx' : Num Δ (fun z => x z.1) := hx.pull Prod.fst some (fun _ _ => rfl)
    exact (skipCells_word hp' (Word.input Δ none) hx').congr (fun z =>
      (Function.iterate_succ_apply' (vectorSkip (dropCell (p z.1)) (x z.1)) z.2 (afterFields (w z.1) 1)).symm)

theorem cell_word (hp : Num Γ p) (hx : Num Γ x) (hw : Word Γ w)
    (hi : Num Γ i) (hj : Num Γ j) :
    Word Γ (fun a => cell (p a) (x a) (w a) (i a) (j a)) := by
  have entry := skipCells_word hp (skipRows_word hp hx hw hi) hj
  exact before_word entry (dropCell_word hp entry)

theorem select_word (h : Word Γ (fun a => (t a).encode))
    {u v : (a : α) → Fin (t a).rows} (hu : Num Γ (fun a => (u a).val))
    (hv : Num Γ (fun a => (v a).val)) :
    Word Γ (fun a => (Faithful.Payload.cosetCodec (t a).degree).option.put
      ((t a).body.2 (u a) (v a))) :=
  (cell_word (degree_num h) (rows_num h) (matrix_word h) hu hv).congr
    (fun a => cell_eq (t a) (u a) (v a))

end GI.RAM.First.Restrict
