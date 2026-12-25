module

public import GIReduce.LogSquared.Coordinates.MaskCursor

@[expose] public section

/-! # The prefix walk reads exactly the old fixed-weight label -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Coordinates.Decompose.Effective
namespace Ranks
variable {X : Type} [DecidableEq X]

namespace Cursor

theorem walk {xs : List X} (hn : xs.Nodup) {s : Cursor} {B : Finset X}
    (h : s.Valid xs B) (i : ℕ) (hi : i < xs.length) :
    (advance^[i] s).hit ↔ xs[i] ∈ B := by
  induction xs generalizing s B i with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := s.next hn h
    cases i with
    | zero => exact hx
    | succ i =>
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      obtain ⟨hx',hn'⟩ := List.nodup_cons.mp hn
      have ne : xs[i] ≠ x := fun he => hx' (he ▸ List.getElem_mem hi')
      rw [Function.iterate_succ_apply,ih hn' ht i hi',List.getElem_cons_succ,
        Finset.mem_erase,and_iff_right ne]

theorem label (n t : ℕ) (i : Fin (Binary.labels n t).length) (j : Fin n) :
    (advance^[j.val] ⟨n,t,i.val⟩).hit ↔ j ∈ ((Binary.labels n t).get i).val := by
  have hj : j.val < (List.finRange n).length := by simp
  have hv : Valid ⟨n,t,i.val⟩ (List.finRange n) ((Binary.labels n t).get i).val := by
    refine ⟨(List.length_finRange).symm,?_⟩
    rw [actual,← Binary.values,List.getElem?_map,List.getElem?_eq_getElem i.isLt]
    rfl
  have hj' : (List.finRange n)[j.val] = j := by rw [List.getElem_finRange]; exact Fin.ext rfl
  rw [walk (List.nodup_finRange n) hv j.val hj,hj']

end Cursor

end Ranks

end GI.LogSquared.Coordinates.Native
end
