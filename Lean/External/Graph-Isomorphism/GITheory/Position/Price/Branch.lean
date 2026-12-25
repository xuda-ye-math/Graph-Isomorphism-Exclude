module

public import GITheory.Position.Price.Reserve

@[expose] public section

/-!
# Four estimates at an internal node

The arithmetic uses only the full permutation order, the supported
five-child weight, and one explicit primitive-order alternative.
-/

namespace GI.Position.Price

def bits (t w q : ℕ) := Nat.clog 2 (q ^ min t w)

variable {t a e q w : ℕ}

theorem bits_le {k r : ℕ} (hq : q ≤ 2^k) (hw : min t w ≤ r) :
    bits t w q ≤ k*r := by
  apply Nat.clog_le_of_le_pow
  rw [pow_mul]
  exact (Nat.pow_le_pow_left hq _).trans (Nat.pow_le_pow_right (by positivity) hw)

theorem leaf_price (hq : q ≤ 2^t) (hw : w ≤ 1) :
    bits t w q + reserve t 1 ≤ 245*t := by
  have h := bits_le hq ((min_le_right t w).trans hw)
  rw [Nat.mul_one] at h
  exact (Nat.add_le_add_right h _).trans (leaf _).le

theorem factorial_power {k : ℕ} (hq : q ≤ a.factorial) (ha : a ≤ 2^k) :
    q ≤ 2^(k*a) := by
  rw [pow_mul]
  exact hq.trans ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left ha a))

/-- The alternatives overlap. No test for distinguishing them is required
in the group algorithm. -/
def Cases (t a e q w : ℕ) : Prop :=
  q ≤ 2^(100*a) ∨ w ≤ 5*e ∨ a ≤ e+1 ∨
    (7 ≤ a ∧ e < a ∧ altSize (a-1) ≤ 2^t ∧ w ≤ a*e)

theorem branch_price (ha : 2 ≤ a) (he : 0 < e) (hm : a*e ≤ 2^t)
    (hq : q ≤ a.factorial) (hc : Cases t a e q w) :
    bits t w q + reserve t (a*e) ≤ a * reserve t e := by
  have hpow := factorial_power hq (lg_double ha)
  have hp := pay ha he hm (level_rise (by omega) he)
  rcases hc with h | h | h | ⟨h7,hle,hh,hw⟩
  · have h1 := bits_le h (min_le_left t w)
    have h2 : 100*a ≤ a*(101+lg e) := by nlinarith
    have h3 := h1.trans (Nat.mul_le_mul_right _ h2)
    rw [Nat.mul_comm _ t] at h3
    exact (Nat.add_le_add_right (h3.trans (Nat.le_add_right _ _)) _).trans hp
  · have h1 := bits_le hpow ((min_le_right t w).trans h)
    rw [show 2*lg a*a*(5*e) = a*e*(10*lg a) by ring] at h1
    exact (Nat.add_le_add_right (h1.trans (Nat.le_add_left _ _)) _).trans hp
  · have he' : a ≤ 2^(lg e + 1) :=
      h.trans (Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide) e))
    have h1 := bits_le (factorial_power hq he') (min_le_left t w)
    have h2 : (lg e+1)*a ≤ a*(101+lg e) := by nlinarith
    have h3 := h1.trans (Nat.mul_le_mul_right _ h2)
    rw [Nat.mul_comm _ t] at h3
    exact (Nat.add_le_add_right (h3.trans (Nat.le_add_right _ _)) _).trans hp
  · have h1 := bits_le hpow ((min_le_right t w).trans hw)
    rw [show 2*lg a*a*(a*e) = a*e*(2*(a*lg a)) by ring] at h1
    exact (Nat.add_le_add_right (h1.trans (Nat.le_add_left _ _)) _).trans
      (pay ha he hm (level_large h7 he hle hh))

end GI.Position.Price
