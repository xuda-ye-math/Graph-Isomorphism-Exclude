module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Replay.Tape

@[expose] public section

/-!
# The physical push and return operations
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay

open Formula Image

universe u

variable {α : Type} {Γ : Context α} {v w p : α → Bits}

theorem enter (a : Word Γ v) (b : Word Γ w) (c : Word Γ p) :
    Word Γ (fun i => entry (v i) (w i) (p i)) :=
  (wrapping a).append ((wrapping b).append c)

theorem tag (n : ℕ) (h : Word Γ v) : Word Γ (fun i => Codec.nat.put n ++ v i) :=
  (Word.const _ (Codec.nat.put n)).append h

theorem returning (h : Word Γ p) (a : Word Γ w) :
    Word Γ (fun i => pop (p i) (w i)) := by
  refine cases_word (bit_isZero h.length) ?_ ?_
  · apply Word.congr (tag 0 (a.reindex Subtype.val))
    intro i
    rw [pop,ite_eq_left i.property]
    rfl
  have t := tag 1 (enter (leading h) (extend (leading (suffix h)) a) (suffix (suffix h)))
  apply Word.congr (t.reindex Subtype.val)
  intro i
  rw [pop,ite_eq_right i.property]
  rfl

theorem update_word (a : Word Γ v) (d : Word Γ w) :
    Word Γ (fun i => update (v i) (w i)) := by
  refine cases_word (bit_isZero d.headField) ?_ ?_
  · have t := returning (suffix (suffix a)) (payload d)
    apply Word.congr (t.reindex Subtype.val)
    intro i
    rw [update,ite_eq_left i.property]
    rfl
  have t := tag 1 (enter (payload d) (Word.const _ (receipts [])) a)
  apply Word.congr (t.reindex Subtype.val)
  intro i
  rw [update,ite_eq_right i.property]
  rfl
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay

