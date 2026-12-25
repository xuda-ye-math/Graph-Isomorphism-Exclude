module

public import Isomorphism.SingleExponential.Budget
public import Isomorphism.Window

@[expose] public section

/-!
# One graph program at three prices

The slower enumeration bound is a regression test on the same program
and exponents. The logarithmic range is uniform in the constant multiplying
the degree bound. The coefficient two covers the rounding of the logarithm
even at order zero.
-/

set_option autoImplicit false

namespace GI.SingleExponential

theorem floor_window (a b K n d : ℕ) (hd : d ≤ K * Nat.log 2 (n + 2)) :
    2 ^ (a * d) * (n + 2) ^ b ≤ (n + 2) ^ (a * K + b) := by
  rw [Nat.pow_add]
  apply Nat.mul_le_mul_right
  apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left a hd))
  rw [← Nat.mul_assoc, Nat.mul_comm (a * K), Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _

theorem ceil_window (K n d : ℕ) (hd : d ≤ K * Nat.clog 2 (n + 2)) :
    d ≤ (2 * K) * Nat.log 2 (n + 2) := by
  have hu := Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)).le
  have hl : 0 < Nat.log 2 (n + 2) := Nat.log_pos (by decide) (by omega)
  rw [Nat.mul_comm 2 K, Nat.mul_assoc]
  exact hd.trans (Nat.mul_le_mul_left _ (by omega))

end GI.SingleExponential

namespace GI

/-- All three guarantees refer to one interpreter program. -/
theorem UniformSingleExponentialGI.regression (h : UniformSingleExponentialGI) :
    ∃ (p : RAM.Program) (a b : ℕ), ∀ n d,
      OnOrder p n d (2 ^ (a * d) * (n + 2) ^ b) ∧
      OnOrder p n d (2 ^ (a * (d * Nat.clog 2 (d + 2))) * (n + 2) ^ b) ∧
      ∀ K, d ≤ K * Nat.clog 2 (n + 2) →
        OnOrder p n d ((n + 2) ^ (a * (2 * K) + b)) := by
  obtain ⟨p, a, b, run⟩ := h.normalized
  refine ⟨p, a, b, fun n d => ?_⟩
  have r : OnOrder p n d (2 ^ (a * d) * (n + 2) ^ b) := run n d
  refine ⟨r, r.mono ?_, fun K hd => r.mono (SingleExponential.floor_window a b _ _ _
    (SingleExponential.ceil_window K n d hd))⟩
  simpa only [SingleExponentialBudget, EnumerationBudget, Enumeration.degreeExponent,
    one_mul] using SingleExponential.budget_le_enumeration 1 a b n d

end GI
