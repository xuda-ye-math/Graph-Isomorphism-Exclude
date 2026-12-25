module

public import GIE.Graphs.Threshold
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

/-! # A common cost parameter for the two boundary algorithms -/

namespace GIE.Threshold

def padded (y : ℕ) := 2^(Nat.sqrt y+1)

theorem square_padded (y : ℕ) : y ≤ (Nat.clog 2 (padded y+2))^2 := by
  have h : Nat.sqrt y+1 ≤ Nat.clog 2 (padded y+2) := by
    have p := Nat.le_pow_clog (by decide : 1 < 2) (padded y+2)
    by_contra! a
    have v : 2^Nat.clog 2 (padded y+2) ≤ padded y :=
      Nat.pow_le_pow_right (by decide) a.le
    omega
  exact (Nat.lt_succ_sqrt y).le.trans (by rw [← sq]; exact Nat.pow_le_pow_left h 2)

theorem padding_price (y : ℕ) (hy : 1 ≤ y) : (Nat.clog 2 (padded y+2))^2 ≤ 9*y := by
  have hs : 1 ≤ Nat.sqrt y := by
    by_contra h
    have v := Nat.lt_succ_sqrt y
    rw [show Nat.sqrt y = 0 by omega] at v
    omega
  have hpow : padded y+2 ≤ 2^(Nat.sqrt y+2) := by
    have v : 2^1 ≤ 2^(Nat.sqrt y+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_one] at v
    rw [padded,Nat.pow_succ 2 (Nat.sqrt y+1)]
    omega
  have h := (Nat.clog_le_of_le_pow hpow).trans (show Nat.sqrt y+2 ≤ 3*Nat.sqrt y by omega)
  apply (Nat.pow_le_pow_left h 2).trans
  rw [Nat.mul_pow,sq (Nat.sqrt y)]
  exact Nat.mul_le_mul_left 9 (Nat.sqrt_le y)

theorem log_linear (b : ℕ) (hb : 2 ≤ b) : Nat.clog 2 (b+2) ≤ b := by
  apply Nat.clog_le_of_le_pow
  induction hb with
  | refl => decide
  | step _ ih =>
    rw [Nat.pow_succ,Nat.mul_two]
    omega

theorem log_positive (b : ℕ) : 1 ≤ Nat.clog 2 (b+2) := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (b+2)
  by_contra a
  rw [show Nat.clog 2 (b+2) = 0 by omega] at h
  omega

def slow (b : ℕ) := padded (b * Nat.clog 2 (b+2))

theorem slow_limit {b : ℕ} (hb : 2 ≤ b) :
    (Nat.clog 2 (max (b^5) (slow b) + 2))^2 ≤ 25 * (b * Nat.clog 2 (b+2)) := by
  rcases le_total (slow b) (b^5) with h|h
  · rw [max_eq_left h]
    have e : b+2 ≤ (b+2)^1 := by simp
    apply (Nat.pow_le_pow_left (clog_power b 5 _ (fifth_parameter b b 1 e)) 2).trans
    rw [mul_pow,sq (Nat.clog 2 (b+2))]
    exact Nat.mul_le_mul_left 25 (Nat.mul_le_mul_right _ (log_linear b hb))
  · rw [max_eq_right h]
    exact (padding_price _ (Nat.mul_pos (by omega : 0 < b) (log_positive b))).trans
      (Nat.mul_le_mul_right _ (by decide : 9 ≤ 25))

end GIE.Threshold
