module

public import Isomorphism.First.Alternative.Kernel.Extraction

@[expose] public section

/-!
# Uniform formulas for extension and projection

The first word is either the source packet or the selected list.
The second word always contains the count and the owner vector.
Both expressions are total on all pairs of bit strings.
-/

namespace GI.RAM.FrameTable.Kernel

open Formula First

variable {α : Type} {Γ : Context α} {m n i j : α → ℕ} {rows key : α → Bits}

theorem top_num (hn : Num Γ n) (hr : Word Γ rows) (hk : Word Γ key)
    (hi : Num Γ i) (hj : Num Γ j) :
    Num Γ (fun z => top (n z) (rows z) (key z) (i z) (j z)) := by
  have u := Parent.locate_num hn hk hj
  have v := Meet.image_num (hn.add (Num.const _ 1)) hr hi u
  exact Parent.lookup_num hk (v.sub (Num.const _ 1))

theorem entry_num (hm : Num Γ m) (hn : Num Γ n) (hr : Word Γ rows) (hk : Word Γ key)
    (hi : Num Γ i) (hj : Num Γ j) :
    Num Γ (fun z => entry (m z) (n z) (rows z) (key z) (i z) (j z)) := by
  have left := (top_num hn hr hk hi hj).add (Num.const _ 1)
  have right := hm.add (Meet.image_num (hn.add (Num.const _ 1)) hr hi (hj.sub hm))
  exact hj.iteLt hm left right

theorem value_num (hm : Num Γ m) (hn : Num Γ n) (hr : Word Γ rows)
    (hi : Num Γ i) (hj : Num Γ j) :
    Num Γ (fun z => value (m z) (n z) (rows z) (i z) (j z)) :=
  (Meet.image_num ((hm.add hn).add (Num.const _ 1)) hr hi (hm.add hj)).sub hm

theorem request_word : Word two (fun z => request z.1 z.2) := by
  have hm := Word.snd.headField
  have hn := Word.snd.field (Num.const _ 1)
  have hr := Word.fst.afterFields (Num.const _ 1)
  have read := entry_num hm.lift.lift hn.lift.lift hr.lift.lift Word.snd.lift.lift
    (Num.index two).lift (Num.index two.bind)
  have row := Meet.writeRow_word (hm.add hn).lift
    (f := fun z => entry (field z.1.2 0) (field z.1.2 1) (inputRows z.1.1) z.1.2 z.2) read
  exact hm.put.append ((hm.add hn).put.append (hr.headField.put.append
    (Word.tabulate' hr.headField row)))

theorem output_word : Word two (fun z => output z.1 z.2) := by
  have hm := Word.snd.headField
  have hn := Word.snd.field (Num.const _ 1)
  have read := value_num hm.lift.lift hn.lift.lift Word.fst.lift.lift
    (Num.index two).lift (Num.index two.bind)
  have row := Meet.writeRow_word hn.lift
    (f := fun z => value (field z.1.2 0) (field z.1.2 1) z.1.1 z.2) read
  exact hn.put.append (Word.fst.headField.put.append (Word.tabulate' Word.fst.headField row))

end GI.RAM.FrameTable.Kernel
