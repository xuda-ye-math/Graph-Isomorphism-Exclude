module

public import GITheory.Position.Child
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integer estimates for the position forest

Use a binary integer logarithm throughout. The large-local-group case
can be paid for with six times the local log bound, using a square
bound on the number of children.
-/

namespace GI.Position.Price

abbrev lg (n : ℕ) := Nat.log 2 n

variable {a b t : ℕ}

theorem lg_le (h : a ≤ 2^t) : lg a ≤ t := by
  simpa only [Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b := 2) h

theorem lg_mul_lower (ha : 0 < a) (hb : 0 < b) :
    lg a + lg b ≤ lg (a*b) := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.pow_log_le_self 2 ha.ne') (Nat.pow_log_le_self 2 hb.ne')

theorem lg_mul_upper (ha : 0 < a) (hb : 0 < b) :
    lg (a*b) ≤ a + lg b := by
  have h := Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self (n := a)) hb
  have hb' : b < 2 ^ (lg b + 1) := Nat.lt_pow_succ_log_self (by decide) b
  have ht : a*b < 2 ^ (a + lg b + 1) := by
    rw [Nat.add_assoc, pow_add]
    exact h.trans (Nat.mul_lt_mul_of_pos_left hb' (by positivity))
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (Nat.mul_pos ha hb).ne' ht)

theorem lg_double (ha : 2 ≤ a) : a ≤ 2^(2*lg a) := by
  have h : 0 < lg a := Nat.log_pos (by decide) ha
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) a).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold lg at *; omega))

theorem half_power {k : ℕ} (hk : 3 ≤ k) (ha : k+k ≤ a-1) :
    k^k ≤ altSize (a-1) := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [alt_twice (by omega)]
  exact (Nat.mul_le_mul (show 2 ≤ k.factorial from
    Nat.factorial_le (show 2 ≤ k by omega)) (Nat.pow_le_pow_left (Nat.le_succ k) k)).trans
      (Nat.factorial_mul_pow_le_factorial.trans (Nat.factorial_le ha))

theorem large_local (ha : 7 ≤ a) (h : altSize (a-1) ≤ 2^t) :
    a * lg a ≤ 6 * t := by
  let k := (a-1)/2
  have hk : 3 ≤ k := by unfold k; omega
  have he : k+k ≤ a-1 := by unfold k; omega
  have hu : a ≤ 2*k+2 := by unfold k; omega
  have hq : a ≤ k^2 := by nlinarith
  have hkt : lg a * k ≤ 2*t := by
    apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
    calc
      _ = (2 ^ lg a)^k := pow_mul _ _ _
      _ ≤ (k^2)^k := Nat.pow_le_pow_left ((Nat.pow_log_le_self 2 (by omega : a ≠ 0)).trans hq) _
      _ = (k^k)^2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 k]
      _ ≤ (2^t)^2 := Nat.pow_le_pow_left ((half_power hk he).trans h) _
      _ = 2^(2*t) := by rw [← pow_mul, Nat.mul_comm]
  have h3 : a ≤ 3*k := by omega
  exact (Nat.mul_le_mul_right _ h3).trans (by nlinarith)

end GI.Position.Price
