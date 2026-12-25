module

public import GIMachine.First.Atom.Extract.Step

@[expose] public section

/-!
# Bounded iteration of the visible descent

The original input list can have any length. Every child is a
compressed normal piece on the same number of points. Its encoding
therefore fits the same polynomial capacity at every level.
-/

namespace GI.RAM.First.Atom.Extract.Task

open Formula Image

theorem child_bound (t : Task) : t.child.word.length ≤ capacity t.v.n := by
  have h : (t.part.gens.map t.v.act).length ≤ t.v.n * t.v.n := by
    rw [List.length_map,← pow_two,← t.v.size]
    exact t.part.length
  rw [child_word]
  apply ((Codec.permutation _).list_length_le _ ((t.v.n+1)*(t.v.n+1)) (fun g _ => ?_)).trans
  · exact Nat.add_le_add (Nat.add_le_add_right h _) (Nat.mul_le_mul_right _ h)
  · rw [← pow_two]
    exact Tables.Size.permutation le_rfl g

theorem walk_bound (t : Task) (k : ℕ) :
    (t.walk k).word.length ≤ t.word.length + capacity t.v.n := by
  induction k with
  | zero => exact Nat.le_add_right _ _
  | succ k ih =>
    rw [walk_succ,next]
    split
    · exact ih
    · have h := (t.walk k).child_bound
      rw [degree] at h
      exact h.trans (Nat.le_add_left _ _)

variable {α : Type} {Γ : Context α} (hp : PieceComputer) (t : α → Task)
    (hn : Num Γ (fun a => (t a).v.n)) (hw : Word Γ (fun a => (t a).word))

include hp hn hw in
theorem walk_word {k : α → ℕ} (hk : Num Γ k) :
    Word Γ (fun a => ((t a).walk (k a)).word) := by
  let v := fun a i => ((t a).walk i).word
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  let u := fun z : α × ℕ => (t z.1).walk z.2
  have h₁ : Num Δ (fun z => (t z.1).v.n) := hn.pull Prod.fst some (fun _ _ => rfl)
  have h₂ : Num Δ (fun z => (u z).v.n) := h₁.congr (fun z => ((t z.1).degree z.2).symm)
  have h₃ : Word Δ (fun z => (u z).word) := Word.input Δ none
  have q := hn.mul hn
  have w := hn.add (Num.const _ 1)
  have size := hw.length.add ((q.add (Num.const _ 1)).add (q.mul (w.mul w)))
  apply Word.iterate (v := v) hw hk _ size (fun a i _ => walk_bound (t a) i)
  exact (next_word hp u h₂ h₃).congr (fun z =>
    congrArg Task.word ((t z.1).walk_succ z.2).symm)

end GI.RAM.First.Atom.Extract.Task
