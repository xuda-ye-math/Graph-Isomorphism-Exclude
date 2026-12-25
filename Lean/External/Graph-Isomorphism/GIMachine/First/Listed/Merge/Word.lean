module

public import GIMachine.First.Listed.Merge.Raw

@[expose] public section

/-!
# Polynomial expressions for the merger

All loop counts, offsets and permutation entries come from the input
word. In particular, the scan for the first success only shortens a
suffix of that word, so its storage bound holds on arbitrary streams.
-/

namespace GI.RAM.First.Listed.Merge

open Formula Restrict

variable {α : Type} {Γ : Context α} {p i : α → ℕ} {w b : α → Bits}

theorem advance_length (v : Bits) : (advance v).length ≤ v.length := by
  rw [advance]
  split
  · exact le_rfl
  · rw [List.length_tail]; omega

theorem advance_word (hw : Word Γ w) : Word Γ (fun x => advance (w x)) :=
  hw.iteTop hw (Blocks.tail_word hw)

theorem record_word (hp : Num Γ p) (hw : Word Γ w) :
    Word Γ (fun x => record (p x) (w x)) :=
  before_word hw (dropCell_word hp hw)

theorem first_word (hp : Num Γ p) (hw : Word Γ w) :
    Word Γ (fun x => first (p x) (w x)) := by
  let v := fun x n => advance^[n] (afterFields (w x) 1)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  apply record_word hp
  apply Word.iterate (v := v) (hw.afterFields (Num.const _ 1)) hw.headField _ hw.length
  · intro x n _
    exact (iter_length advance_length _ n).trans (afterFields_length _ _)
  · exact (advance_word (Word.input Δ none)).congr (fun _ =>
      (Function.iterate_succ_apply' ..).symm)

theorem entry_word (hp : Num Γ p) (hw : Word Γ w) (hi : Num Γ i) :
    Word Γ (fun x => entry (p x) (w x) (i x)) :=
  record_word hp (skipCells_word hp hw hi)

theorem rep_word (hp : Num Γ p) (hw : Word Γ w) :
    Word Γ (fun x => rep (p x) (w x)) :=
  (Blocks.tail_word hw).afterFields
    (((hp.add (Num.const _ 1)).mul (Blocks.length_num hw)).add (Num.const _ 1))

theorem generators_word (hp : Num Γ p) (hw : Word Γ w) :
    Word Γ (fun x => generators (p x) (w x)) :=
  before_word ((Blocks.tail_word hw).afterFields (Num.const _ 1)) (rep_word hp hw)

theorem tally_word (hw : Word Γ w) : Word Γ (fun x => tally (w x)) :=
  hw.iteTop ((Blocks.length_num hw).add (Num.const _ 1)).ones (Word.const _ [])

theorem chunk_word (hp : Num Γ p) (hb : Word Γ b) (hw : Word Γ w) :
    Word Γ (fun x => chunk (p x) (b x) (w x)) := by
  have value := Blocks.delta_num hp.lift hw.lift hb.lift (Num.index Γ)
  have row := Meet.writeRow_word hp (f := fun x j => Blocks.delta (p x) (w x) (b x) j + 1)
    (value.add (Num.const _ 1))
  exact hw.iteTop (row.append (generators_word hp hw)) (Word.const _ [])

theorem raw_word (hp : Num Γ p) (hw : Word Γ w) :
    Word Γ (fun x => raw (p x) (w x)) := by
  have first := first_word hp hw
  have item := entry_word hp.lift hw.lift (Num.index Γ)
  have count := (Word.tabulate' hw.headField (tally_word item)).length
  have rows := Word.tabulate' hw.headField (chunk_word hp.lift first.lift item)
  exact first.iteTop ((Word.bit _ true).append
    ((count.put.append rows).append (rep_word hp first))) (Word.bit _ false)

end GI.RAM.First.Listed.Merge
