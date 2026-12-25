module

public import Mathlib.Tactic.Ring
public import GIModel.SingleExponential
public import GITheory.Bound.Enumeration.Scale

@[expose] public section

/-!
# Short requests and local work

The threshold for a recursive call is the same as for the enumeration
algorithm. Only a fixed power of the single exponential is available
for local work. A factorial scan needs an explicit order test.
-/

namespace GI.SingleExponential

abbrev requestScale (d : ℕ) := (Scales.mk d).P

abbrev workScale (d : ℕ) := (Scales.mk d).W

theorem work_pos (d : ℕ) : 0 < workScale d := Nat.pow_pos (by decide)

theorem request_pos (d : ℕ) : 0 < requestScale d := (Scales.mk d).P_pos

theorem work_mono : Monotone workScale :=
  fun _ _ h => Nat.pow_le_pow_right (by decide) h

theorem request_mono : Monotone requestScale := Enumeration.request_mono

theorem degree_le_request (d : ℕ) : d + 2 ≤ requestScale d := (Scales.mk d).degree_le_P

theorem two_le_request (d : ℕ) : 2 ≤ requestScale d := (Scales.mk d).two_le_P

variable {d s a b N : ℕ}

theorem degree_le_work (hd : 5 ≤ d) : d + 2 ≤ workScale d :=
  (show d + 2 ≤ d + 4 by omega).trans (Enumeration.degree_pow hd).le

theorem two_le_work (hd : 5 ≤ d) : 2 ≤ workScale d :=
  (Nat.le_add_left _ _).trans (degree_le_work hd)

theorem request_le_work_pow (hd : 2 ≤ d) : requestScale d ≤ workScale d ^ 64 :=
  (Scales.mk d).P_le_W_pow hd

/-- A fixed power of the logarithm is enough for each short-domain calculation. -/
theorem fixed_log_price (hd : 2 ≤ d) (k : ℕ) :
    2 ^ ((Scales.mk d).r ^ k) ≤ workScale d ^ (2 ^ (k ^ 2) * 4) := by
  change _ ≤ (2 ^ d) ^ (2 ^ (k ^ 2) * 4)
  rw [← Nat.pow_mul, Nat.mul_comm d]
  exact Nat.pow_le_pow_right (by decide) ((Scales.mk d).r_pow_le hd k)

theorem eta_le_work_sq (hd : 5 ≤ d) : Bound.CurrentTop.eta d ≤ workScale d ^ 2 := by
  have hm := degree_le_work hd
  have hlog : Nat.clog 2 (d + 2) ≤ d := Nat.clog_le_of_le_pow hm
  rw [sq]
  exact (Enumeration.eta_le hd).trans
    (Nat.mul_le_mul (by omega) (by omega))

theorem affordable_factorial (h : s * Nat.clog 2 (s + 2) ≤ d) :
    s.factorial ≤ workScale d :=
  (Enumeration.factorial_le_work s).trans (Nat.pow_le_pow_right (by decide) h)

/-- A scan may also spend a polynomial factor when its own test allows it. -/
theorem affordable_scan (hN : 1 < N) (h : s * Nat.clog 2 (s + 2) ≤ a * d + b * Nat.clog 2 N) :
    s.factorial ≤ workScale d ^ a * (2 * N) ^ b := by
  apply (Enumeration.factorial_le_work s).trans
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
  rw [Nat.pow_add, Nat.mul_comm a, Nat.mul_comm b, Nat.pow_mul, Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Binary.pow_clog_le hN) _)

theorem inflated_work (d : ℕ) (hN : 0 < N) :
    workScale (d + 2 + Nat.clog 2 N) ≤ 8 * workScale d * N := by
  change 2 ^ (d + 2 + Nat.clog 2 N) ≤ 8 * 2 ^ d * N
  have h : 2 ^ Nat.clog 2 N ≤ 2 * N := by
    rcases eq_or_lt_of_le (show 1 ≤ N from hN) with hn | hn
    · have : N = 1 := by omega
      simp [this]
    · exact Binary.pow_clog_le hn
  rw [Nat.pow_add, Nat.pow_add]
  exact (Nat.mul_le_mul_left _ h).trans (le_of_eq (by ring))

end GI.SingleExponential
