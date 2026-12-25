module

public import GIMachine.First.Wreath.Projection
public import GIMachine.First.Meet.Expressions

@[expose] public section

/-!
# Polynomial formula for the wreath reply
-/

namespace GI.RAM.First.Blocks

open Formula

variable {α : Type} {Γ : Context α} {s q i j : α → ℕ} {w : α → Bits}

theorem tail_word (hw : Word Γ w) : Word Γ (fun x => (w x).tail) :=
  (hw.drop (Num.const _ 1)).congr (fun _ => List.drop_one)

theorem coordinate_num (hs : Num Γ s) (hq : Num Γ q) (hw : Word Γ w)
    (hi : Num Γ i) (hj : Num Γ j) :
    Num Γ (fun a => coordinate (s a) (q a)
      (Meet.image (q a+q a*s a+1) (w a) (i a)) (j a)) := by
  let read {f : α × ℕ → ℕ} (hf : Num Γ.bind f) := Meet.image_num ((hq.add (hq.mul hs)).add (Num.const _ 1)).lift hw.lift hi.lift hf
  let position := hq.lift.add ((hs.lift.mul (Num.index Γ)).add hj.lift)
  exact Num.sum' hq (Num.iteEq (read (Num.index Γ)) (Num.const _ 1)
    ((read position).sub hq.lift) (Num.const _ 0))

theorem pull_word (hs : Num Γ s) (hq : Num Γ q) (hw : Word Γ w) :
    Word Γ (fun a => pull (s a) (q a) (w a)) := by
  have read := coordinate_num hs.lift.lift hq.lift.lift hw.lift.lift
    (Num.index Γ).lift (Num.index Γ.bind)
  exact hw.headField.put.append (Word.tabulate' (hw.headField.add (Num.const _ 1))
    (Meet.writeRow_word hs.lift (f := fun z => coordinate (s z.1) (q z.1)
      (Meet.image (q z.1+q z.1*s z.1+1) (w z.1) z.2)) read))

theorem recover_word : Word two (fun z => recover (field z.2 0) (field z.2 1) z.1) :=
  Word.fst.iteTop ((Word.bit _ true).append
    (pull_word Word.snd.headField (Word.snd.field (Num.const _ 1)) (tail_word Word.fst)))
    (Word.bit _ false)

end GI.RAM.First.Blocks
