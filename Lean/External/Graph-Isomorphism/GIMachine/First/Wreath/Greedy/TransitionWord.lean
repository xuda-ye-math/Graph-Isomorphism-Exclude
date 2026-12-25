module

public import GIMachine.First.Wreath.Greedy.Transition

@[expose] public section

/-!
# Compiling the matching update and the bounded state sequence
-/

namespace GI.RAM.First.Blocks.Greedy

open GI.Faithful Formula

variable {α : Type} {Γ : Context α} {v : α → Instance}
    {s q i : α → ℕ} {w matrix : α → Bits}

theorem current_word (hw : Word Γ w) : Word Γ (fun x => current (w x)) :=
  (tail_word hw).afterFields (Num.const _ 1)

theorem index_num (hw : Word Γ w) : Num Γ (fun x => index (w x)) :=
  (tail_word hw).headField

theorem position_num (hw : Word Γ w) (hi : Num Γ i) :
    Num Γ (fun x => position (w x) (i x)) :=
  ((current_word hw).field (hi.add (Num.const _ 1))).sub (Num.const _ 1)

theorem candidate_num (hs : Num Γ s) (hq : Num Γ q) (hm : Word Γ matrix)
    (hw : Word Γ w) (hi : Num Γ i) :
    Num Γ (fun x => candidate (s x) (q x) (matrix x) (w x) (i x)) :=
  present_num (Restrict.cell_word hs hq hm (index_num hw) (position_num hw hi))

theorem updated_word (hq : Num Γ q) (hw : Word Γ w) (hi : Num Γ i) :
    Word Γ (fun x => updated (q x) (w x) (i x)) := by
  have idx := index_num hw
  have y := swap_num idx.lift hi.lift (Num.index Γ)
  have r := Meet.writeRow_word hq
    (f := fun x k => position (w x) (swap (index (w x)) (i x) k) + 1)
    ((position_num hw.lift y).add (Num.const _ 1))
  exact (Word.bit _ true).append ((idx.add (Num.const _ 1)).put.append r)

theorem advance_word (hs : Num Γ s) (hq : Num Γ q) (hm : Word Γ matrix) (hw : Word Γ w) :
    Word Γ (fun x => advance (s x) (q x) (matrix x) (w x)) := by
  have f := candidate_num hs.lift hq.lift hm.lift hw.lift (Num.index Γ)
  have j := choose_num hq (index_num hw)
    (f := fun x => candidate (s x) (q x) (matrix x) (w x)) f
  exact hw.iteTop (Word.iteEq j hq (Word.bit _ false) (updated_word hq hw j)) (Word.bit _ false)

theorem initial_word (hq : Num Γ (fun x => (v x).arity)) :
    Word Γ (fun x => trace (v x) 0) := by
  have idRow := Meet.writeRow_word hq (f := fun _ i => i+1) ((Num.index Γ).add (Num.const _ 1))
  have r := (Word.bit _ true).append ((Word.const _ (Codec.nat.put 0)).append idRow)
  exact r.congr (fun x => by
    rw [Meet.writeRow_eq _ (1 : Perm (v x).arity) (fun _ => rfl)]
    rfl)

def capacity (n : ℕ) := 1 + (n+1 + (n+1 + n*(n+1)))

theorem capacity_num (hq : Num Γ q) : Num Γ (fun x => capacity (q x)) := by
  have a := hq.add (Num.const _ 1)
  exact (Num.const _ 1).add (a.add (a.add (hq.mul a)))

theorem trace_length (v : Instance) (i : ℕ) (hi : i ≤ v.arity) :
    (trace v i).length ≤ capacity v.arity := by
  rw [trace]
  cases rounds v.edge i with
  | none => exact Nat.le_add_right 1 _
  | some π =>
    rw [state,active,List.length_cons,List.length_append,Codec.nat_length,capacity]
    have := Codec.permutation_length_le π
    omega

theorem walk_word (hw : Word Γ (fun x => (v x).wire)) :
    Word Γ (fun x => trace (v x) (v x).arity) := by
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => trace (v z.1) z.2)
  have q := arity_num hw
  apply Word.iterate (v := fun x => trace (v x)) (initial_word q) q _ (capacity_num q)
    (fun x => trace_length (v x))
  have ws : Word Δ (fun z => (v z.1).wire) := hw.pull Prod.fst some (fun _ _ => rfl)
  have t : Word Δ (fun z => trace (v z.1) z.2) := Word.input Δ none
  exact (advance_word (degree_num ws) (arity_num ws) (matrix_word ws) t).congr
    (fun z => advance_eq (v z.1) z.2)

end GI.RAM.First.Blocks.Greedy
