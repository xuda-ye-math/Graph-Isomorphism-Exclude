module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Budget

@[expose] public section

/-!
# Counting field branches at a large level

All parent pairs can split into separate field actions without increasing the
exponent of the delayed batch.  The large-level threshold gives more room
than the coarse estimate for an unbranched table needs.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization

private theorem tableRowPrice {b t : ℕ} (ht : 4 ≤ t) (hb : b < (t + 1) ^ 8) :
    b ≤ t ^ 12 := by
  have h1 : (t + 1) ^ 2 ≤ 2 * t ^ 2 := by nlinarith
  have h2 : 16 ≤ t ^ 4 := le_trans (by decide : 16 ≤ 4 ^ 4) (Nat.pow_le_pow_left ht 4)
  calc
    b ≤ ((t + 1) ^ 2) ^ 4 := by rw [← pow_mul]; exact hb.le
    _ ≤ (2 * t ^ 2) ^ 4 := Nat.pow_le_pow_left h1 4
    _ = 16 * t ^ 8 := by ring
    _ ≤ t ^ 4 * t ^ 8 := Nat.mul_le_mul_right _ h2
    _ = t ^ 12 := by rw [← pow_add]

/-- Even after padding each pair to the full derived index bound, all requests fit
the original orbit exponent. -/
theorem large_level_field_count {s b c : ℕ} (hs : 1 ≤ s)
    (h : 2 ^ (largeLevelC * s) ≤ b) (hc : 32 ≤ c) :
    2 ^ (2 * s) * (b * b) ≤ eighthRoot b ^ c := by
  let t := eighthRoot b
  have ht : 4 ≤ t := by
    have h16 : 16 ≤ largeLevelC * s :=
      (by decide : 16 ≤ largeLevelC).trans (Nat.le_mul_of_pos_right _ hs)
    have h4 : 4 ^ 8 ≤ b := (Nat.pow_le_pow_right (by decide : 0 < 2) h16).trans h
    by_contra! hlt
    exact (lt_eighthRoot_succ_pow b).not_ge
      ((Nat.pow_le_pow_left (show t + 1 ≤ 4 by omega) 8).trans h4)
  have hb : b ≤ t ^ 12 := tableRowPrice ht (lt_eighthRoot_succ_pow b)
  have he : 2 ^ (2 * s) ≤ t ^ 8 := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
    rw [← pow_mul, ← pow_mul]
    have he' : (2 * s) * 2 ≤ largeLevelC * s := by
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ (by decide : 2 * 2 ≤ largeLevelC)
    exact (Nat.pow_le_pow_right (by decide) he').trans
      (h.trans (hb.trans (Nat.pow_le_pow_right (by omega) (by decide))))
  calc
    2 ^ (2 * s) * (b * b) ≤ t ^ 8 * (t ^ 12 * t ^ 12) :=
      Nat.mul_le_mul he (Nat.mul_le_mul hb hb)
    _ = t ^ 32 := by ring
    _ ≤ t ^ c := Nat.pow_le_pow_right (by omega) hc

end GI.Auxiliary.SingleExponential.Components.Synchronization
