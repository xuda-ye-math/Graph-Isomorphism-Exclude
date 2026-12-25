module

public import GIMachine.First.Affine.Data
public import GIMachine.First.Wreath.View

@[expose] public section

/-!
# Reading the header of an upper table

The base and column markers use the same generator encoding.
Skipping each marker consumes a suffix of the original word. The
following bit count separates the saved adjusted table from the
packet for the current row action.
-/

namespace GI.RAM.First.Affine.Upper

open Formula GI.Tables.Fixed

def skip (n : ℕ) (w : Bits) := afterFields w ((n+1) * field w 0 + 1)

theorem skips (n : ℕ) : Restrict.Skips (Codec.permutation n).list (skip n) :=
  Blocks.after_list

variable {α : Type} {Γ : Context α} {n : α → ℕ} {w : α → Bits}

theorem skip_word (hn : Num Γ n) (hw : Word Γ w) :
    Word Γ (fun i => skip (n i) (w i)) :=
  hw.afterFields (((hn.add (Num.const _ 1)).mul hw.headField).add (Num.const _ 1))

theorem many_word {m : α → ℕ} (hn : Num Γ n) (hw : Word Γ w) (hm : Num Γ m) :
    Word Γ (fun i => (skip (n i))^[m i] (w i)) := by
  let v := fun i j => (skip (n i))^[j] (w i)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  refine Word.iterate (v := v) hw hm ?_ hw.length (fun i j _ =>
    Restrict.iter_length (fun _ => afterFields_length _ _) _ j)
  have h : Num Δ (fun z => n z.1) := hn.pull Prod.fst some (fun _ _ => rfl)
  exact (skip_word h (Word.input Δ none)).congr
    (fun _ => (Function.iterate_succ_apply' ..).symm)

theorem after_markers (L : ∀ i, List (List (Faithful.Perm (n i))))
    (hn : Num Γ n) (hw : Word Γ (fun i => (Codec.permutation (n i)).list.list.put (L i) ++ w i)) :
    Word Γ w := by
  apply (many_word hn (hw.afterFields (Num.const _ 1)) hw.headField).congr
  intro i
  let c := (Codec.permutation (n i)).list
  let u := Codec.nat.put (L i).length
  let v := (L i).flatMap c.put
  change (skip (n i))^[field ((u ++ v) ++ w i) 0] (afterFields ((u ++ v) ++ w i) 1) = _
  rw [List.append_assoc]
  unfold u
  rw [field_zero, Restrict.after_one]
  exact (skips _).many (L i) (w i)

def lists {b : ℕ} (g : List (Faithful.Perm b)) (l : List (List (Faithful.Perm b))) :=
  (Codec.permutation b).list.put g ++ (Codec.permutation b).list.list.put l

theorem splitLists (g : ∀ i, List (Faithful.Perm (n i)))
    (l : ∀ i, List (List (Faithful.Perm (n i)))) (u t : α → Bits)
    (h : Word Γ (fun i => (Codec.nat.put (n i) ++
      (lists (g i) (l i) ++ (Codec.nat.put (u i).length ++ u i))) ++ t i)) :
    Num Γ n ∧ Word Γ (fun i => lists (g i) (l i)) ∧ Word Γ u ∧ Word Γ t := by
  let v := fun i => Codec.nat.put (u i).length ++ (u i ++ t i)
  have hn : Num Γ n :=
    h.headField.congr (fun _ => by rw [List.append_assoc, field_zero])
  have rest : Word Γ (fun i => lists (g i) (l i) ++ v i) :=
    (h.afterFields (Num.const _ 1)).congr (fun _ => by
      rw [List.append_assoc, Restrict.after_one, List.append_assoc, List.append_assoc])
  have rows : Word Γ (fun i => (Codec.permutation (n i)).list.list.put (l i) ++ v i) :=
    (skip_word hn rest).congr (fun _ => by rw [lists, List.append_assoc]; exact skips _ _ _)
  have hv := after_markers l hn rows
  have hp := (Restrict.before_word rest hv).congr (fun _ => Restrict.before_append _ _)
  have both : Word Γ (fun i => u i ++ t i) :=
    (hv.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)
  have len : Num Γ (fun i => (u i).length) := hv.headField.congr (fun _ => field_zero _ _)
  have ht : Word Γ t := (both.drop len).congr (fun _ => List.drop_left)
  exact ⟨hn,hp,(Restrict.before_word both ht).congr (fun _ => Restrict.before_append _ _),ht⟩

theorem split {a : ℕ} {d k : α → ℕ} {x : ∀ i, ImageTask (d i) (k i)}
    (z : ∀ i, Radical.State (x i) a) (u t : α → Bits)
    (h : Word Γ (fun i => (Codec.nat.put (x i).b ++
      (profile (z i) ++ (Codec.nat.put (u i).length ++ u i))) ++ t i)) :
    Num Γ (fun i => (x i).b) ∧ Word Γ (fun i => profile (z i)) ∧ Word Γ u ∧ Word Γ t :=
  splitLists (fun i => visible (z i).base) (fun i => markers (z i)) u t h

end GI.RAM.First.Affine.Upper
