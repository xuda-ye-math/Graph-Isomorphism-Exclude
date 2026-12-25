module

public import GIMachine.First.Listed.Pack.Build

@[expose] public section

/-!
# Bounded word expressions for the nested driver stacks

The formula reads the two column degrees and the list length. To
reverse the inner list of frames while keeping the bit order within
each frame, first reverse each frame, then reverse their concatenation.
-/

namespace GI.RAM.First.Listed.Pack

open Formula

variable {α : Type} {Γ : Context α} {p q i j : α → ℕ} {w : α → Bits}

theorem frame_word (hw : Word Γ w) : Word Γ (fun x => Driver.frame (w x)) :=
  (hw.length.put.append hw).congr (fun _ => (Driver.frame_word _).symm)

theorem degree_num (hw : Word Γ w) : Num Γ (fun x => degree (w x)) :=
  hw.field (Num.const _ 1)

theorem arity_num (hw : Word Γ w) : Num Γ (fun x => arity (w x)) :=
  Num.iteEq hw.headField (Num.const _ 0) (hw.field (Num.const _ 2))
    (hw.field ((degree_num hw).add (Num.const _ 2)))

theorem matrix_word (hp : Num Γ p) (hq : Num Γ q) (hw : Word Γ w) :
    Word Γ (fun x => matrix (p x) (q x) (w x)) := by
  let one := Num.const Γ 1
  let stride := (hp.add hq).add (Num.const _ 2)
  have v := hw.afterFields ((stride.mul hw.headField).add one)
  have b := (v.afterFields (Num.const _ 2)).afterFields (hp.add one)
  have c := b.afterFields (((hp.add one).mul b.headField).add one)
  exact c.afterFields ((stride.mul c.headField).add one)

theorem column_num (hp : Num Γ p) (hq : Num Γ q) (hw : Word Γ w) (hi : Num Γ i)
    (hj : Num Γ j) : Num Γ (fun x => column (p x) (q x) (w x) (i x) (j x)) :=
  (Meet.image_num ((hp.add hq).add (Num.const _ 2)) hw hi
    ((hp.add (Num.const _ 1)).add hj)).sub (Num.const _ 1)

theorem read_word (hp : Num Γ p) (hq : Num Γ q) (hw : Word Γ w) (hi : Num Γ i)
    (hj : Num Γ j) : Word Γ (fun x => read (p x) (q x) (w x) (i x) (j x)) :=
  Restrict.cell_word hp hq (matrix_word hp hq hw) hj (Blocks.inverse_num hq
    (f := fun x => column (p x) (q x) (w x) (i x))
    (column_num hp.lift hq.lift hw.lift hi.lift (Num.index Γ)) hj)

theorem inner_word (hp : Num Γ p) (hq : Num Γ q) (hw : Word Γ w) (hi : Num Γ i) :
    Word Γ (fun x => inner (p x) (q x) (w x) (i x)) :=
  (Word.tabulate' hq (frame_word
    (read_word hp.lift hq.lift hw.lift hi.lift (Num.index Γ))).reverse).reverse

theorem build_word (hw : Word Γ w) : Word Γ (fun x => build (w x)) := by
  have hp := degree_num hw
  have hq := arity_num hw
  have unit := inner_word hp.lift hq.lift hw.lift (Num.index Γ)
  have assembled := Word.tabulate' hw.headField (frame_word unit)
  exact hp.put.append (hw.headField.put.append assembled)

end GI.RAM.First.Listed.Pack
