module

public import GIReduce.Algebra.Finite.Transport.Engine

@[expose] public section

/-!
# Polynomial count for the solvable transport recursion

On dimension n the budget is n^30 leaves. A commuting action needs at
most n leaves. A spanning family of width k needs at most n k^29.
These two sharper budgets pay for the coset branches without losing a
factor on unbalanced cuts. This is a count of calls, separate from the
cost of executing a selector or the individual linear operations.
-/

namespace GI.FiniteAlgebra.Dispatch.Engine

universe u v w

theorem pay {a b : ℕ} (h : a ≤ b) : a^30 ≤ a*b^29 := by
  rw [pow_succ' _ 29]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 29)

theorem cut_budget {a b n : ℕ} (h : a+b = n) : a^30 + b^30 ≤ n^30 := by
  have h₁ := pay (show a ≤ n by omega)
  have h₂ := pay (show b ≤ n by omega)
  refine (Nat.add_le_add h₁ h₂).trans ?_
  rw [← add_mul,h,pow_succ' _ 29]

theorem branch_budget (n m : ℕ) (hm : 2 ≤ m) :
    m^14 * (n * (n/m)^29) ≤ n^30 := by
  rw [mul_left_comm,pow_succ' _ 29]
  apply Nat.mul_le_mul_left
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 0 < m)
    (by decide : 14 ≤ 29))).trans
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (Nat.mul_div_le _ _) _

variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] [DecidableEq P]
    {D extra : ℕ} (E : Engine.{u,v} p P D extra)

def narrow (k : ℕ)
    (small : ∀ N, ∀ x, 0 < N.dimension → N.dimension ≤ k → N.dimension ≤ D →
      Result (E.hits N x) extra (N.dimension^30))
    (N : Frame.{u,v} p P) (x : E.Job N) (hn : 0 < N.dimension) (hD : N.dimension ≤ D)
    (B : N.Family k) : Result (E.hits N x) extra (N.dimension*k^29) :=
  if h : N.dimension ≤ k then
    (small N x hn h hD).relax (pay h)
  else
    let C := B.cut (Nat.lt_of_not_ge h)
    E.shorten N <| (E.split N x hD C (C.lower.dimension*k^29) (C.upper.dimension*k^29)
      (fun R y => (small R.frame y (R.dimension.symm ▸ C.lower_pos)
        (R.dimension.le.trans (B.cut_small _)) (R.dimension.le.trans (C.lower_lt.le.trans hD))).relax
          ((pay (R.dimension.le.trans (B.cut_small _))).trans
            (Nat.mul_le_mul_right _ R.dimension.le)))
      (fun R y => (narrow k small R.frame y (R.dimension.symm ▸ C.upper_pos)
        (R.dimension.le.trans (C.upper_lt.le.trans hD)) (R.preserve (B.upper C))).relax
          (Nat.mul_le_mul_right _ R.dimension.le))).relax (by rw [← add_mul,C.sum_eq])
termination_by N.dimension
decreasing_by exact R.dimension.trans_lt C.upper_lt

variable (σ : Selector.{u,v} p P)

def positive (N : Frame.{u,v} p P) (x : E.Job N)
    (hn : 0 < N.dimension) (hD : N.dimension ≤ D) :
    Result (E.hits N x) extra (N.dimension^30) :=
  E.shorten N <| match σ.choose N hn with
  | .cut C =>
    (E.split N x hD C (C.lower.dimension^30) (C.upper.dimension^30)
      (fun R y => (positive R.frame y (R.dimension.symm ▸ C.lower_pos)
        (R.dimension.le.trans (C.lower_lt.le.trans hD))).relax (Nat.pow_le_pow_left R.dimension.le _))
      (fun R y => (positive R.frame y (R.dimension.symm ▸ C.upper_pos)
        (R.dimension.le.trans (C.upper_lt.le.trans hD))).relax
          (Nat.pow_le_pow_left R.dimension.le _))).relax (cut_budget C.sum_eq)
  | .commuting s hi ha =>
    (N.branch (a := N.dimension) s hi (E.closed N x) (fun w =>
      (E.abelian σ (N.restrict s) (E.branch N x s w) hn hD ha).replace
        (E.branch_exact N x s w))).relax (by rw [pow_succ _ 29])
  | .blocks s m hm hi B =>
    (N.branch (a := N.dimension*(N.dimension/m)^29) s hi (E.closed N x) (fun w =>
      (E.narrow (N.dimension/m) (fun M z h₁ h₂ h₃ => positive M z h₁ h₃)
        (N.restrict s) (E.branch N x s w) hn hD B).replace
          (E.branch_exact N x s w))).relax (branch_budget _ m hm)
termination_by N.dimension
decreasing_by
  · exact R.dimension.trans_lt C.lower_lt
  · exact R.dimension.trans_lt C.upper_lt
  · exact h₂.trans_lt (Nat.div_lt_self hn hm)

def solve (N : Frame.{u,v} p P) (x : E.Job N) (hD : N.dimension ≤ D) :
    Result (E.hits N x) extra ((N.dimension+1)^30) :=
  if hn : 0 < N.dimension then
    (E.positive σ N x hn hD).relax (Nat.pow_le_pow_left (Nat.le_succ _) _)
  else (E.zero N x (Nat.eq_zero_of_not_pos hn)).relax (Nat.one_le_pow _ _ (Nat.succ_pos _))

end GI.FiniteAlgebra.Dispatch.Engine
