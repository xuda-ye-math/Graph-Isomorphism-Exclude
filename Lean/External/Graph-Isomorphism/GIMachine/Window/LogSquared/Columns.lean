module

public import GIMachine.Window.LogSquared.Request

@[expose] public section

/-!
# Reading fixed-width rows from a cell stream

The width is a count of unary fields. Their bit lengths may differ.
The same selection lemma handles permutation rows and their entries.
-/

namespace GI.Faithful.Window.HJ
open RAM Formula RAM.First Cited Lang

theorem row_length {β : Type} (l : List β) (f : β → Val) (k : ℕ)
    (h : ∀ b, (f b).cells.length = k) :
    (Val.cellsList (l.map f)).length = k*l.length := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.map_cons,cellsList_cons,List.length_append,h,ih,
      List.length_cons,Nat.mul_succ,Nat.add_comm k]

theorem perm_length {n : ℕ} (g : Perm n) : (encPerm g).cells.length = 3+2*n := by
  unfold encPerm
  rw [cells_list,List.length_append,row_length _ _ 2 (by intro; rfl),List.length_finRange]
  rfl

variable {α : Type} {Γ : Context α} {n : α → ℕ} {s : α → List Val}

def Stream (Γ : Context α) (s : α → List Val) :=
  Word Γ (fun a => fields (Val.cellsList (s a)))

theorem unlist (h : Word Γ (fun a => fields (Val.list (s a)).cells)) :
    Num Γ (fun a => (s a).length) ∧ Stream Γ s := by
  constructor
  · apply (h.field (Num.const Γ 1)).congr
    intro a
    rw [cells_list,field_fields _ _ (by simp)]
    rfl
  · apply (h.afterFields (Num.const Γ 3)).congr
    intro a
    rw [cells_list,fields,List.flatMap_append]
    exact Restrict.after_unary [1,(s a).length,(Val.cellsList (s a)).length] _ 0

theorem Stream.split {v : α → Val} (h : Stream Γ (fun a => v a :: s a))
    (hk : Num Γ (fun a => (v a).cells.length)) :
    Word Γ (fun a => fields (v a).cells) ∧ Stream Γ s := by
  have full : Word Γ (fun a => fields (v a).cells ++ fields (Val.cellsList (s a))) := by
    apply Word.congr h
    intro a; rw [cellsList_cons,fields,List.flatMap_append]; rfl
  have t : Stream Γ s := (full.afterFields hk).congr
    (fun a => Restrict.after_unary (v a).cells _ 0)
  exact ⟨(Restrict.before_word full t).congr (fun _ => Restrict.before_append _ _),t⟩

theorem Stream.get {β : α → Type} {l : ∀ a, List (β a)} {f : ∀ a, β a → Val}
    (h : Stream Γ (fun a => (l a).map (f a))) {k : α → ℕ} (hk : Num Γ k)
    (width : ∀ a b, (f a b).cells.length = k a)
    {i : ∀ a, Fin (l a).length} (hi : Num Γ (fun a => (i a).val)) :
    Word Γ (fun a => fields (f a ((l a).get (i a))).cells) := by
  let b := fun a => f a ((l a).get (i a))
  have tail : Stream Γ (fun a => b a :: ((l a).drop ((i a).val+1)).map (f a)) := by
    apply (Word.afterFields h (hk.mul hi)).congr
    intro a
    have eq := congrArg (fun t => Val.cellsList (t.map (f a))) (List.take_append_drop (i a).val (l a))
    rw [List.map_append,cellsList_append,List.drop_eq_getElem_cons (i a).isLt,List.map_cons] at eq
    have len := row_length ((l a).take (i a).val) _ _ (width a)
    rw [List.length_take_of_le (i a).isLt.le] at len
    rw [← eq,fields,List.flatMap_append,← len]
    exact Restrict.after_unary _ _ 0
  exact (tail.split (hk.congr (fun a => (width a _).symm))).1

end GI.Faithful.Window.HJ
