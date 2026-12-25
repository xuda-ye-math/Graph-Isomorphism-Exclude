module

public import GITheory.FPT.Ledger
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Charge
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Capacity

@[expose] public section

/-!
# Adaptive tree size from the local allowance alone

The measure is defined by well-founded recursion on the labels.
No finite execution tree, callback fuel or valid external reply is
assumed. The depth and root mass bounds are used only at the end.
-/

namespace GI.Tasks.Branch.Program

universe u v w i k

variable {B : Branch.{u,v,w}} {E : Type i} {Response : E → Type k}
    (P : B.Program Response) (x : B.Node) (f : ∀ q, Response q)


def Balanced : Prop :=
  ∀ x (r : B.Calls Response x) (f : ∀ q, Response q), B.Allowance x (P.visits x r f)

private theorem sum_count {I : Type v} (l : List I) (g : I → ℕ) (h : I → ℝ)
    (hle : ∀ i, ↑(g i) ≤ h i) : ↑(l.map g).sum ≤ (l.map h).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.cast_add]
    exact add_le_add (hle i) ih

variable (h : P.Balanced)
include h

theorem count_le : ↑(P.count f x) ≤ B.credit x := by
  induction x using B.wellFounded.induction with
  | h x ih =>
    rw [P.unfold_count,Nat.cast_add,Nat.cast_one]
    exact (add_le_add le_rfl (sum_count (P.trace x f) _ _ fun q =>
      ih _ (B.step x q))).trans (B.capacity _ _ (h x _ f))

theorem count_pow {N K E : ℕ} (hn : 1 ≤ N) (hk : (B.label x).kind ≠ .vector)
    (hr : (B.label x).rank ≤ K * Nat.log 2 N) (hm : B.mass x ≤ (N:ℝ)^2)
    (he : GI.CFSG.Scale.creditBits*K + 8 ≤ E) : P.count f x ≤ N^E := by
  have hN : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hn
  have hlog : (2:ℝ)^Nat.log 2 N ≤ (N:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hn)
  have ht : ((2:ℝ)^GI.CFSG.Scale.creditBits)^(B.label x).rank ≤ (N:ℝ)^(GI.CFSG.Scale.creditBits*K) := by
    apply (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hr).trans
    rw [← pow_mul,← mul_assoc,mul_comm _ (Nat.log 2 N),pow_mul]
    exact pow_le_pow_left₀ (by positivity) hlog _
  have hb := P.count_le x f h
  rw [credit,weight,ite_eq_right hk] at hb
  have hl := hb.trans (mul_le_mul ht
    (pow_le_pow_left₀ (zero_le_one.trans (B.positive x)) hm 4)
    (by positivity) (by positivity))
  rw [← pow_mul,← pow_add] at hl
  exact_mod_cast hl.trans (pow_le_pow_right₀ hN he)

end GI.Tasks.Branch.Program
