module

public import GIReduce.Bound.LogSquared.HJ.Weight
public import GITheory.Bound.LogSquared.Arithmetic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# From two real logarithms to a uniform integer bit budget
-/

namespace GI.Faithful.Window.HJ

theorem log_rank (n : ℕ) :
    Real.log ((rank n : ℝ)+2) ≤ 3 * Real.log ((n : ℝ)+2) := by
  have h : rank n + 2 ≤ (n+2)^3 := by
    have hh : rank n ≤ n+6 := by unfold rank; omega
    nlinarith [Nat.zero_le (n^3)]
  have h' := Real.log_le_log (by positivity : 0 < (rank n : ℝ)+2)
    (show (rank n : ℝ)+2 ≤ ((n : ℝ)+2)^3 by exact_mod_cast h)
  rw [Real.log_pow] at h'
  norm_num at h'
  exact h'

theorem log_order (n : ℕ) :
    Real.log ((n : ℝ)+2) ≤ (Nat.clog 2 (n+2) : ℝ) * Real.log 2 := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_pow_clog (b := 2) (by decide) (n+2))

theorem search_price (a : ℝ) (ha : 0 ≤ a) :
    ∃ c : ℕ, ∀ n : ℕ,
      Real.exp (a * Real.log ((n : ℝ)+2) * Real.log ((rank n : ℝ)+2)) ≤
        (2 : ℝ) ^ (c * Nat.clog 2 (n+2)^2) := by
  obtain ⟨c, hc⟩ := exists_nat_ge (3 * a * Real.log 2)
  refine ⟨c, fun n => ?_⟩
  have hpos := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hl := Real.log_pos (show (1:ℝ) < n+2 by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hr := Real.log_pos (show (1:ℝ) < (rank n:ℝ)+2 by
    linarith [Nat.cast_nonneg (α := ℝ) (rank n)])
  let l : ℝ := Nat.clog 2 (n+2)
  have hh : Real.log ((n:ℝ)+2) ≤ l * Real.log 2 := log_order n
  have hd := (log_rank n).trans (mul_le_mul_of_nonneg_left hh (by norm_num))
  calc
    _ ≤ Real.exp (a * (l * Real.log 2) * (3 * (l * Real.log 2))) := by
      rw [Real.exp_le_exp]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hh ha) hd hr.le
        (mul_nonneg ha (hl.le.trans hh))
    _ = Real.exp ((3 * a * Real.log 2) * (l^2 * Real.log 2)) := by congr 1; ring
    _ ≤ Real.exp ((c:ℝ) * (l^2 * Real.log 2)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (by positivity))
    _ = _ := by
      rw [← mul_assoc, show (c:ℝ) * l^2 = ((c * Nat.clog 2 (n+2)^2 : ℕ) : ℝ) by
        unfold l; push_cast; rfl, Real.exp_nat_mul, Real.exp_log (by norm_num)]

variable {q : Task} {s : List (Perm q.n)}

theorem price (a : ℝ) (K m : ℕ) (ha : 0 ≤ a) :
    ∃ c b : ℕ, ∀ (q : Task) (s : List (Perm q.n)), Prepared q s →
      ∀ cost : ℕ, (cost : ℝ) ≤
        Real.exp (a * Real.log ((q.n:ℝ)+2) * Real.log ((rank q.n:ℝ)+2)) * K *
          (((state q.n s (src q) (tgt q)).wt:ℝ) + 1)^m →
        cost ≤ LogSquaredBudget c b q.n q.n := by
  obtain ⟨c,hc⟩ := search_price a ha
  refine ⟨c, K + (100 + 4)*m, fun t l hl cost h => ?_⟩
  have hk := LogSquaredBudget.constant K t.n t.n
  have hu := LogSquaredBudget.constant 100 t.n t.n
  simp only [LogSquaredBudget, Nat.zero_mul, pow_zero, one_mul] at hk hu
  have hw := (state_weight hl).trans (Nat.mul_le_mul_right _ hu)
  rw [← pow_add] at hw
  have hh := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hc t.n) (Nat.cast_nonneg K)) (by positivity))
  have hh' : cost ≤ 2^(c * Nat.clog 2 (t.n+2)^2) * K *
      ((state t.n l (src t) (tgt t)).wt + 1)^m := by exact_mod_cast hh
  unfold LogSquaredBudget
  rw [pow_add (t.n+2) K, pow_mul (t.n+2), ← Nat.mul_assoc]
  exact hh'.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hk) (Nat.pow_le_pow_left hw _))

end GI.Faithful.Window.HJ
