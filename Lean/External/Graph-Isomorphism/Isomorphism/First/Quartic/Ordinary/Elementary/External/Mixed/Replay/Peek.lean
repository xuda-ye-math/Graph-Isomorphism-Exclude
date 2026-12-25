module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Replay.Run

@[expose] public section

/-!
# Reading a completed child by its occurrence index
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay

open Formula Image

universe u

variable {α : Type} {Γ : Context α} {z : α → Bits} {n : α → ℕ}

theorem retreat (h : Word Γ z) (hn : Num Γ n) :
    Word Γ (fun i => (rest^[n i]) (z i)) := by
  let v := fun i k => (rest^[k]) (z i)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun a => v a.1 a.2)
  refine Word.iterate (v := v) h hn ?_ h.length ?_
  · apply (suffix (Word.input Δ none)).congr
    intro a
    rw [show Δ.val none a = v a.1 a.2 from rfl]
    simp only [v,Function.iterate_succ_apply']
  intro i j hj
  clear hj
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    change ((rest^[j+1]) (z i)).length ≤ _
    rw [Function.iterate_succ_apply']
    apply le_trans _ ih
    simp [v,rest,body]

theorem receipt (l : α → List Bits) (h : Word Γ (fun i => receipts (l i)))
    (hn : Num Γ n) (w : α → Bits) (tail : α → List Bits)
    (cut : ∀ i, (l i).drop (n i) = w i :: tail i) : Word Γ w := by
  apply (leading (retreat (payload h) hn)).congr
  intro i
  rw [receipts,body_tag]
  have eq : ∀ (xs : List Bits) (k : ℕ), (rest^[k]) (xs.flatMap wrap) =
      (xs.drop k).flatMap wrap := by
    intro xs k
    induction k generalizing xs with
    | zero => simp
    | succ k ih =>
      cases xs with
      | nil =>
        rw [Function.iterate_succ_apply]
        rw [show rest ([].flatMap wrap) = [].flatMap wrap from rfl,ih,List.drop_nil,List.drop_nil]
      | cons a as =>
        rw [Function.iterate_succ_apply,List.flatMap_cons,rest_wrap,ih]
        rfl
  rw [eq,cut,List.flatMap_cons,part_wrap]
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay

