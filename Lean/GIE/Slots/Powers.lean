module

public import Mathlib.Data.Nat.Log

@[expose] public section

/-! # Fixed powers for the common index estimate -/

namespace GIE.Slots

theorem fourth_lower {d : ℕ} (hd : 2 ≤ d) : 4 ≤ d^4 := by
  exact Nat.le_trans (by decide) (Nat.pow_le_pow_left hd 4)

theorem square_absorb {d : ℕ} (hd : 2 ≤ d) : 2*d^2+1 ≤ d^4 := by
  have h1 : 4 ≤ d ^ 2 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hd 2)
  have h2 : 4 * d ^ 2 ≤ d ^ 4 := by
    rw [show d ^ 4 = d ^ (2 + 2) from rfl, Nat.pow_add]
    exact Nat.mul_le_mul_right (d ^ 2) h1
  omega

theorem five_absorb {d n : ℕ} (hd : 2 ≤ d) (h : n/5 ≤ d^2) : n ≤ d^6 := by
  have h1 : 4 ≤ d ^ 2 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hd 2)
  have h4 : 16 ≤ d ^ 4 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hd 4)
  have h2 : 16 * d ^ 2 ≤ d ^ 6 := by
    rw [show d ^ 6 = d ^ (4 + 2) from rfl, Nat.pow_add]
    exact Nat.mul_le_mul_right (d ^ 2) h4
  omega

theorem transfer_power {d b m k : ℕ} (hd : 2 ≤ d) (h : b ≤ (d^4)^m)
    (hk : 4*m ≤ k) : b ≤ d^k := by
  rw [← Nat.pow_mul] at h
  exact Nat.le_trans h (Nat.pow_le_pow_right (by omega) hk)

end GIE.Slots
