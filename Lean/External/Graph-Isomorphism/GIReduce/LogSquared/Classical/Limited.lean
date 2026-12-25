module

public import GITheory.LogSquared.Classical.Limited
public import GIReduce.Algebra.Finite.Cost.Permutation.Orbit

@[expose] public section

/-!
# Charging orbit search by a cover instead of the ambient set

Use the same plan as in the full-domain calculation, with a numerical
round bound. The width estimate applies inside every pruning pass.
-/

namespace GI.LogSquared.Classical.Natural
open GI.FiniteAlgebra.PermutationProgram

variable {G X : Type*} [Group G] [DecidableEq G] [DecidableEq X]
    (A : RightAction G X) (x : X) {b : ℕ}

theorem prune_bound (hc : Covered (A.act x) b) (l : List G) :
    Computes A (prune x l) (Sift.prune A x l) (l.length*(b*3)) := by
  induction l with
  | nil => exact Computes.ret _ _ _
  | cons r l ih =>
    rw [prune,Sift.prune,List.length_cons,Nat.succ_mul]
    refine ih.bind ?_
    have hl := width A x hc (Sift.prune_nodup A x l)
    exact ((select_spec (different_spec A x r) _).thenRet (r :: ·)).relax
      (Nat.mul_le_mul_right _ hl)

theorem rounds_bound (hc : Covered (A.act x) b) (s : List G) (i : ℕ) :
    Computes A (stages x s i) (Sift.stages A x s i) (i*orbitRound b s.length) := by
  induction i with
  | zero => exact Computes.ret _ _ _
  | succ i ih =>
    rw [stages,Sift.stages,Nat.succ_mul]
    refine ih.bind ?_
    have hl := width A x hc (Sift.stages_nodup A x s i)
    unfold orbitRound
    refine ((expand_spec A s _).relax
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)).bind ?_
    refine (prune_bound A x hc _).relax (Nat.mul_le_mul_right _ ?_)
    rw [Sift.expand_length]
    exact Nat.mul_le_mul_right _ hl

end GI.LogSquared.Classical.Natural

