module

public import GITheory.Bound.Cost.Scale
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Lifting a letter bound to the parameter scale

The number of letters in a weighted auxiliary request is at most
two degree units plus the support threshold. The factor below is a
uniform integer constant even at the smallest internal degree.
-/

namespace GI.Selection

def letterFactor : ℕ := 2^23

theorem letters_le {v t : ℕ} (s : Scales) (hd : 2 ≤ s.d) (ht : t ≤ 100000*s.r^2)
    (hv : v ≤ 2*s.d+t) : v ≤ letterFactor*s.d := by
  have h := s.r_pow_le hd 2
  unfold letterFactor
  omega

theorem log_shift {x y c : ℕ} (hy : y ≤ 2^c * x) :
    Nat.log 2 y ≤ c + Nat.log 2 x := by
  by_cases hz : y = 0
  · simp [hz]
  have h : y < 2^(c + Nat.log 2 x + 1) := by
    rw [add_assoc,pow_add]
    exact lt_of_le_of_lt hy (Nat.mul_lt_mul_of_pos_left
      (Nat.lt_pow_succ_log_self (by decide) _) (Nat.pow_pos (by decide)))
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow hz h)

theorem loglog_shift {d v : ℕ} (hv : v ≤ letterFactor*d) :
    loglogUp v ≤ 6*loglogUp d := by
  unfold letterFactor at hv
  have h₁ := log_shift (x := d+4) (y := v+4) (c := 23) (by omega)
  have h₂ := log_shift (x := 1+Nat.log 2 (d+4)) (y := 1+Nat.log 2 (v+4)) (c := 5)
    (by omega)
  unfold loglogUp
  omega

theorem letter_price {v : ℕ} (s : Scales) (hv : v ≤ letterFactor*s.d) :
    (Scales.mk v).F ≤ s.F^(letterFactor*6) := by
  unfold Scales.F
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.mul_le_mul hv (loglog_shift hv)).trans_eq (by ring)

theorem letter_scan {v : ℕ} (s : Scales) (hv : v ≤ letterFactor*s.d) :
    v.factorial ≤ 2^((24*letterFactor)*(s.d*s.r)) := by
  have hr := s.r_pos
  have h : v ≤ 2^(23+s.r) := by
    rw [pow_add]
    exact hv.trans (Nat.mul_le_mul_left _ (le_trans (Nat.le_add_right _ _)
      (Nat.le_pow_clog (by decide) (s.d+2))))
  have hf : v.factorial ≤ v^v := by
    clear hv h
    induction v with
    | zero => simp
    | succ v ih =>
      rw [Nat.factorial_succ,pow_succ']
      exact Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (Nat.le_succ v) _))
  refine (hf.trans (Nat.pow_le_pow_left h _)).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide)
    ((Nat.mul_le_mul (by omega : 23+s.r ≤ 24*s.r) hv).trans_eq (by ring))

end GI.Selection
