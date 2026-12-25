module

public import GIModel.Enumeration
public import GITheory.Bound.Pass.LogSize

@[expose] public section

/-!
# Scales for the two faithful passes

A request has a factor of at most a fixed power of `2 ^ (clog₂(d+2))²`.
A local computation may enumerate a group on d letters. Its factor is a
fixed power of `2 ^ (d * clog₂(d+2))`. Only the former scale is used in
the test for descending to another faithful question.
-/

namespace GI.Enumeration

abbrev requestScale (d : ℕ) := (Scales.mk d).P

theorem request_pos (d : ℕ) : 0 < requestScale d := (Scales.mk d).P_pos

theorem work_pos (d : ℕ) : 0 < workScale d := Nat.pow_pos (by decide)

theorem request_mono : Monotone requestScale :=
  fun _ _ h => Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_left (Nat.clog_mono_right _ (Nat.add_le_add_right h 2)) 2)

theorem work_mono : Monotone workScale :=
  fun _ _ h => Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul h (Nat.clog_mono_right _ (Nat.add_le_add_right h 2)))

theorem degree_le_request (d : ℕ) : d + 2 ≤ requestScale d := (Scales.mk d).degree_le_P

theorem two_le_request (d : ℕ) : 2 ≤ requestScale d := (Scales.mk d).two_le_P

theorem factorial_le_work (d : ℕ) : d.factorial ≤ workScale d := by
  rw [workScale, degreeExponent, Nat.mul_comm d, Nat.pow_mul]
  exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left
    ((Nat.le_add_right d 2).trans (Nat.le_pow_clog (by decide) _)) _)

variable {d : ℕ}

theorem degree_pow (hd : 5 ≤ d) : d + 4 < 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    rw [Nat.pow_succ]
    omega

theorem request_le_work (hd : 5 ≤ d) : requestScale d ≤ workScale d := by
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.pow_two]
  exact Nat.mul_le_mul_right _ (Nat.clog_le_of_le_pow
    ((show d + 2 ≤ d + 4 by omega).trans (degree_pow hd).le))

theorem degree_le_work (hd : 5 ≤ d) : d + 2 ≤ workScale d :=
  (degree_le_request d).trans (request_le_work hd)

theorem two_le_work (hd : 5 ≤ d) : 2 ≤ workScale d :=
  (two_le_request d).trans (request_le_work hd)

theorem loglog_le (hd : 5 ≤ d) : loglogUp d ≤ Nat.clog 2 (d + 2) := by
  have hl := Nat.log_lt_of_lt_pow (by omega : d + 4 ≠ 0) (degree_pow hd)
  rw [loglogUp, Nat.add_comm 1 (Nat.log _ _)]
  exact Nat.log_lt_of_lt_pow (by omega : 1 + Nat.log 2 (d + 4) ≠ 0)
    ((show 1 + Nat.log 2 (d + 4) < d + 2 by omega).trans_le (Nat.le_pow_clog (by decide) _))

theorem old_work_le (hd : 5 ≤ d) : (Scales.mk d).F ≤ workScale d :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (loglog_le hd))

theorem eta_le (hd : 5 ≤ d) : Bound.CurrentTop.eta d ≤ degreeExponent d :=
  max_le ((show 2 ≤ d by omega).trans (Nat.le_mul_of_pos_right _ (Scales.mk d).r_pos))
    (Nat.clog_le_of_le_pow (factorial_le_work d))

end GI.Enumeration
