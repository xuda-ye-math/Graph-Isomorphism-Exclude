module

public import GIReduce.Algebra.Finite.Bezout

@[expose] public section

/-!
# A right fold over the prime list

The first projection of every intermediate pair is bounded by the
sum of the two input integers. This remains true for zero arguments,
where the gcd need not be bounded by its first argument.
-/

namespace GI.RAM.Quartic.Norm

open GI.FiniteAlgebra

variable {H : Type} [Group H] (m N : ℕ) (x : H) (f : ℕ → H) (l : List ℕ)

def folded (i : ℕ) := merge m N x f (l.drop (l.length - i))

theorem folded_zero : folded m N x f l 0 = (m,x) := by simp [folded,merge]

theorem folded_last : folded m N x f l l.length = merge m N x f l := by simp [folded]

theorem folded_step (i : Fin l.length) :
    folded m N x f l (i.val+1) =
      combine (folded m N x f l i.val) (complementAt (l.get i.rev) N, f (l.get i.rev)) := by
  have eq : l.length - i.val = i.rev.val + 1 := by
    simp only [Fin.val_rev]
    omega
  have t : l.drop (l.length - (i.val+1)) = l.get i.rev :: l.drop (l.length - i.val) := by
    rw [eq]
    exact (List.cons_get_drop_succ (l := l) (n := i.rev)).symm
  rw [folded,folded,t,merge]

theorem merge_bound : (merge m N x f l).1 ≤ m + N := by
  induction l with
  | nil => exact Nat.le_add_right m N
  | cons r l ih =>
    change Nat.gcd (merge m N x f l).1 (complementAt r N) ≤ m + N
    by_cases h : complementAt r N = 0
    · rw [h,Nat.gcd_zero_right]
      exact ih
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.gcd_dvd_right _ _)).trans
      ((Nat.div_le_self _ _).trans (Nat.le_add_left _ _))

end GI.RAM.Quartic.Norm
