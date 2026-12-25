module

public import GIMachine.First.Meet.Formatter
public import GIMachine.First.Restrict.Select
public import GIMachine.Graph.Rooted.Formula.Assign

@[expose] public section

/-!
# Polynomial word expressions for the single-block operations

All programs below use two input words. The first is local data and
the second is the original table. Invalid encodings are immaterial to
the semantic statements, but the expressions are total on bit strings.
-/

namespace GI.RAM.First.Meet

open Formula

variable {α : Type} {Γ : Context α} {p x i j : α → ℕ} {w : α → Bits}

theorem image_num (hp : Num Γ p) (hw : Word Γ w) (hi : Num Γ i) (hj : Num Γ j) :
    Num Γ (fun a => image (p a) (w a) (i a) (j a)) :=
  hw.field (((hp.mul hi).add hj).add (Num.const _ 2))

theorem writeRow_word (hp : Num Γ p) {f : α → ℕ → ℕ}
    (hf : Num Γ.bind (fun z => f z.1 z.2)) : Word Γ (fun a => writeRow (p a) (f a)) :=
  hp.put.append (Word.fields hp hf)

theorem padRow_word (hp : Num Γ p) {f : α → ℕ → ℕ}
    (hf : Num Γ.bind (fun z => f z.1 z.2)) : Word Γ (fun a => padRow (p a) (f a)) :=
  (hp.add (Num.const _ 1)).put.append ((Num.const _ 1).put.append
    (Word.fields (f := fun a j => f a j+1) hp (hf.add (Num.const _ 1))))

theorem pad_word (hp : Num Γ p) (hw : Word Γ w) :
    Word Γ (fun a => pad (p a) (w a)) := by
  let stride := hp.add (Num.const _ 1)
  have read := image_num stride.lift.lift hw.lift.lift (Num.index Γ).lift (Num.index Γ.bind)
  exact hw.headField.put.append (Word.tabulate' (hw.headField.add (Num.const _ 1))
    (padRow_word hp.lift (f := fun z => image (p z.1+1) (w z.1) z.2) read))

theorem strip_word (hp : Num Γ p) (hw : Word Γ w) :
    Word Γ (fun a => strip (p a) (w a)) := by
  let stride := hp.add (Num.const _ 2)
  have read := image_num stride.lift.lift hw.lift.lift (Num.index Γ).lift
    ((Num.index Γ.bind).add (Num.const _ 1))
  exact hw.headField.put.append (Word.tabulate' (hw.headField.add (Num.const _ 1))
    (writeRow_word hp.lift (f := fun z j => image (p z.1+2) (w z.1) z.2 (j+1) - 1)
      (read.sub (Num.const _ 1))))

theorem ambientBits_word (hp : Num Γ p) (hx : Num Γ x) (hw : Word Γ w) :
    Word Γ (fun a => ambientBits (p a) (x a) (w a)) := by
  let stride := (hp.add hx).add (Num.const _ 2)
  have read := image_num stride.lift.lift hw.lift.lift (Num.index Γ).lift (Num.index Γ.bind)
  have rows := Word.tabulate' hw.headField
    (padRow_word hp.lift (f := fun z => image (p z.1+x z.1+2) (w z.1) z.2) read)
  have last := padRow_word hp (f := fun _ j => j+1) ((Num.index Γ).add (Num.const _ 1))
  exact (hw.headField.add (Num.const _ 1)).put.append (rows.append last)

private theorem tail (hw : Word Γ w) : Word Γ (fun a => (w a).tail) :=
  (hw.drop (Num.const _ 1)).congr (fun _ => List.drop_one)

theorem ask_word : Word two (fun z => ask z.1 z.2) := by
  have degree := Word.snd.headField
  have top := (degree.add (Num.const _ 1)).put
  have second := Restrict.dropCell_word degree Word.fst
  have group := ambientBits_word degree (Word.snd.field (Num.const _ 1))
    (Word.snd.afterFields (Num.const _ 2))
  have left := pad_word degree (tail Word.fst)
  have right := pad_word degree (tail second)
  have form := (Word.bit two true).append (top.append (group.append (left.append right)))
  exact Word.fst.iteTop (second.iteTop form (Word.bit _ false)) (Word.bit _ false)

theorem recover_word : Word two (fun z => recover z.1 z.2) :=
  Word.fst.iteTop ((Word.bit _ true).append (strip_word Word.snd.headField (tail Word.fst)))
    (Word.bit _ false)

end GI.RAM.First.Meet
