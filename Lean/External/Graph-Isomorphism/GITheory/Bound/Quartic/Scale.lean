module

public import GITheory.Bound.Pass.LogSize
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# G3. Integer scales for the quartic algorithm

External request counts and lengths use the square of the degree in the
exponent. Internal computations have a separate allowance with a fourth
power. The scales are evaluated at the actual internal degree.
-/

namespace GI.Quartic

open GI.Bound.CurrentTop

def requestScale (d : ℕ) : ℕ := 2 ^ (d ^ 2)

def workScale (d : ℕ) : ℕ := 2 ^ (d ^ 4)

theorem request_pos (d : ℕ) : 0 < requestScale d := Nat.pow_pos (by decide)

theorem work_pos (d : ℕ) : 0 < workScale d := Nat.pow_pos (by decide)

theorem request_mono : Monotone requestScale :=
  fun _ _ h => Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left h _)

theorem work_mono : Monotone workScale :=
  fun _ _ h => Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left h _)

theorem request_le_work (d : ℕ) : requestScale d ≤ workScale d := by
  apply Nat.pow_le_pow_right (by decide)
  rw [show 4 = 2 * 2 from rfl, Nat.pow_mul]
  exact Nat.le_self_pow (by decide) _

theorem factorial_le_request (d : ℕ) : d.factorial ≤ requestScale d :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (Bound.Monomial.log_factorial d)

variable {d : ℕ}

theorem degree_pow (hd : 5 ≤ d) : d + 2 ≤ 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.pow_succ]
    omega

theorem degree_le_request (hd : 5 ≤ d) : d + 2 ≤ requestScale d :=
  (degree_pow hd).trans (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) _))

theorem two_le_request (hd : 5 ≤ d) : 2 ≤ requestScale d :=
  (Nat.le_add_left _ _).trans (degree_le_request hd)

theorem two_le_work (hd : 5 ≤ d) : 2 ≤ workScale d :=
  (two_le_request hd).trans (request_le_work _)

theorem eta_le_mul_clog (hd : 5 ≤ d) :
    eta d ≤ d * Nat.clog 2 (d + 2) := by
  have hp : 0 < Nat.clog 2 (d + 2) := Nat.clog_pos (by decide) (by omega)
  apply max_le ((show 2 ≤ d by omega).trans (Nat.le_mul_of_pos_right _ hp))
  apply Nat.clog_le_of_le_pow
  rw [Nat.mul_comm d, Nat.pow_mul]
  exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left
    ((Nat.le_add_right d 2).trans (Nat.le_pow_clog (by decide) _)) _)

theorem eta_le_square (hd : 5 ≤ d) : eta d ≤ d ^ 2 := by
  rw [Nat.pow_two]
  exact (eta_le_mul_clog hd).trans
    (Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow (degree_pow hd)))

/-- Dividing the predecessor of the rounded logarithm into three
parts gives the constant in the local transport estimate. -/
theorem clog_cube_succ (D : ℕ) : (Nat.clog 2 (D + 1)) ^ 3 ≤ 27 * D := by
  by_cases h : D = 0
  · simp [h]
  let r := Nat.clog 2 (D + 1)
  let u := (r - 1) / 3
  have hr : r ≤ 3 * (u + 1) := by unfold u; omega
  have ht : 2 ^ (r - 1) < D + 1 :=
    Nat.pow_pred_clog_lt_self 2 (by omega : 1 < D + 1)
  calc
    _ ≤ (3 * 2 ^ u) ^ 3 := Nat.pow_le_pow_left
      (hr.trans (Nat.mul_le_mul_left _ (Binary.succ_le_pow _))) _
    _ = 27 * 2 ^ (u * 3) := by rw [Nat.mul_pow, ← Nat.pow_mul]
    _ ≤ 27 * 2 ^ (r - 1) := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _))
    _ ≤ 27 * D := by omega

theorem clog_cube (hd : 5 ≤ d) : (Nat.clog 2 (d + 2)) ^ 3 ≤ 64 * d :=
  (clog_cube_succ (d + 1)).trans (by omega)

theorem eta_cube (hd : 5 ≤ d) : eta d ^ 3 ≤ 64 * d ^ 4 := by
  calc
    _ ≤ (d * Nat.clog 2 (d + 2)) ^ 3 := Nat.pow_le_pow_left (eta_le_mul_clog hd) _
    _ = d ^ 3 * (Nat.clog 2 (d + 2)) ^ 3 := Nat.mul_pow _ _ _
    _ ≤ d ^ 3 * (64 * d) := Nat.mul_le_mul_left _ (clog_cube hd)
    _ = _ := by ring

end GI.Quartic
