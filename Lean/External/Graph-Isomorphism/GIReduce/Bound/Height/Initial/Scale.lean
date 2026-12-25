module

public import GITheory.Bound.Pass.LogSize
public import GITheory.FPT.Prices
public import GITheory.FPT.Ledger

@[expose] public section

/-!
# Analytic change of size for the task tree

Only estimates use the enlarged argument. The original inputs, graph
parameter, and all individual group actions remain the same.
-/

namespace GI.Bound.HeightScale

open CurrentTop

set_option exponentiation.threshold 1024

noncomputable def power : ℕ := 2 ^ (520 + 3 * CFSG.Scale.shift)

noncomputable def logPower : ℕ := 520 + 3 * CFSG.Scale.shift + 1

noncomputable def rankPower : ℕ := 2 ^ 584 * CFSG.Scale.cube

noncomputable def countPower : ℕ := 2 ^ 590 * CFSG.Scale.cube

noncomputable def degreePower : ℕ := 2 ^ 591 * CFSG.Scale.cube

noncomputable def visitExponent : ℕ := CFSG.Scale.creditBits * rankPower + 8

theorem power_eq : power = 2 ^ 520 * CFSG.Scale.cube := by
  rw [power, CFSG.Scale.cube_eq, pow_add]

theorem rankPower_eq : rankPower = 2 ^ logPower * 2 ^ 63 := by
  rw [logPower, pow_succ]
  change rankPower = power * 2 * 2 ^ 63
  rw [power_eq, rankPower]
  omega

theorem rankPower_pos : 0 < rankPower :=
  Nat.mul_pos (Nat.pow_pos (by decide)) CFSG.Scale.cube_pos

noncomputable def expand (N : ℕ) := N ^ power

variable {N : ℕ}

theorem self_le (N : ℕ) : N ≤ expand N :=
  Nat.le_self_pow (show power ≠ 0 from (Nat.pow_pos (by decide : 0 < 2)).ne') _

theorem log_lower (h : 0 < N) :
    power * Nat.log 2 N ≤ Nat.log 2 (expand N) := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [Nat.mul_comm,Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 h.ne') _

theorem clog_upper (N : ℕ) :
    Nat.clog 2 (expand N) ≤ power * Nat.clog 2 N := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.mul_comm,Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) N) _

theorem log_upper (N : ℕ) :
    Nat.log 2 (expand N) ≤ power * (Nat.log 2 N + 1) := by
  refine (Nat.log_le_clog _ _).trans ((clog_upper _).trans (Nat.mul_le_mul_left _ ?_))
  exact Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le

theorem parameter_linear (d N : ℕ) :
    parameter d (expand N) ≤ power * parameter d N := by
  rw [parameter,parameter,Nat.mul_add]
  exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2)))
    (clog_upper N)

theorem parameter_power (d N : ℕ) :
    parameter d (expand N) ≤ parameter d N ^ logPower := by
  rw [logPower, Nat.pow_succ]
  exact (parameter_linear d N).trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (parameter_min _ _) (520 + 3 * CFSG.Scale.shift)))

theorem parameter_eval (d N k : ℕ) :
    parameter d (expand N) ^ k ≤ parameter d N ^ (logPower * k) := by
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (parameter_power d N) _

noncomputable def adjust (p : Monomial) : Monomial := ⟨p.param,power * p.size⟩

theorem exact_eval (p : Monomial) (T N : ℕ) :
    p.eval T (expand N) = (adjust p).eval T N := by
  simp only [adjust,Monomial.eval,expand,Nat.pow_mul]

theorem log_eval (p : Monomial) (T d N : ℕ) :
    p.eval T (parameter d (expand N)) ≤
      (Monomial.mk p.param (logPower * p.size)).eval T (parameter d N) :=
  Nat.mul_le_mul_left _ (parameter_eval d N _)

end GI.Bound.HeightScale
