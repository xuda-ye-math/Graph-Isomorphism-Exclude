module

public import GIMachine.First.Quartic.Terminal.Rank

@[expose] public section

/-!
# Testing membership and locating the predecessor cache

The entry for a smaller target is addressed by clearing a single bit.
This operation preserves the position of every other target.
-/

namespace GI.RAM.First.Quartic.Terminal

variable {X : Type} [DecidableEq X] (xs : List X) (Y : Finset X)

theorem rank_entry (j : ℕ) (hj : j < xs.length) :
    (rank xs Y).testBit (xs.length - 1 - j) = decide (xs[j] ∈ Y) := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    rw [rank,List.length_cons,Nat.add_sub_cancel]
    cases j with
    | zero =>
      rw [Nat.sub_zero,List.getElem_cons_zero]
      split
      · rw [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (rank_lt xs Y)]
        simp [*]
      · rw [Nat.testBit_lt_two_pow (rank_lt xs Y)]
        simp [*]
    | succ j =>
      have hj' : j < xs.length := by simpa using hj
      rw [List.getElem_cons_succ, ← ih j hj', show xs.length - 1 - j = xs.length - (j+1) by omega]
      split
      · exact Nat.testBit_two_pow_add_gt (by omega) _
      · rfl

theorem rank_erase (hn : xs.Nodup) (j : ℕ) (hj : j < xs.length) (hy : xs[j] ∈ Y) :
    rank xs Y = 2^(xs.length - 1 - j) + rank xs (Y \ {xs[j]}) := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
    rw [List.length_cons,Nat.add_sub_cancel,rank,rank]
    cases j with
    | zero =>
      rw [List.getElem_cons_zero] at hy ⊢
      rw [ite_eq_left hy,Nat.sub_zero,ite_eq_right (by simp)]
      congr 1
      refine rank_ext fun y ha => ?_
      have ne : y ≠ x := by rintro rfl; contradiction
      simp [ne]
    | succ j =>
      rw [List.getElem_cons_succ] at hy ⊢
      have hj' : j < xs.length := by simpa using hj
      have ne : x ≠ xs[j] := by
        intro he
        exact hx (he.symm ▸ List.getElem_mem _)
      have he := ih hn j hj' hy
      rw [show xs.length - 1 - j = xs.length - (j+1) by omega] at he
      simp only [Finset.mem_sdiff,Finset.mem_singleton,ne,not_false_eq_true,and_true]
      split <;> omega

variable {m : ℕ}

theorem member (Z : Finset (Fin m)) (y : Fin m) :
    (address Z).val.testBit (m-1-y.val) = decide (y ∈ Z) := by
  simpa [address] using rank_entry (List.finRange m) Z y.val (by simp)

theorem previous {Z : Finset (Fin m)} {y : Fin m} (hy : y ∈ Z) :
    (address (Z \ {y})).val = (address Z).val - 2^(m-1-y.val) := by
  have h := rank_erase (List.finRange m) Z (List.nodup_finRange m) y.val (by simp)
    (by simpa using hy)
  simp at h
  change rank _ _ = rank _ _ - _
  rw [h,Nat.add_sub_cancel_left]

theorem zero_address (Z : Finset (Fin m)) : (address Z).val = 0 ↔ Z = ∅ := by
  refine ⟨fun h => Finset.eq_empty_iff_forall_notMem.mpr fun y hy => ?_, ?_⟩
  · have t := member Z y
    rw [h,Nat.zero_testBit,decide_eq_true hy] at t
    contradiction
  · rintro rfl
    suffices ∀ xs : List (Fin m), rank xs ∅ = 0 from this _
    intro xs
    induction xs <;> simp_all [rank]

theorem full_address (m : ℕ) : (address (Finset.univ : Finset (Fin m))).val = 2^m - 1 := by
  have aux (xs : List (Fin m)) : rank xs Finset.univ + 1 = 2 ^ xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [rank,ite_eq_left (Finset.mem_univ _), Nat.add_assoc,ih,List.length_cons,pow_succ,Nat.mul_two]
  exact Nat.eq_sub_of_add_eq (by simpa [address] using aux (List.finRange m))

end GI.RAM.First.Quartic.Terminal
