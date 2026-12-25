module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Bridge

@[expose] public section

/-!
# The orbit parameter of a failed large level

A failed large level with `b` parents has at most `b * b` ordered pairs.
Each pair admits at most `2 ^ (2 * s)` field branches. The retained
ordinary schedule uses `t = ⌊b^(1/8)⌋` and charges each entry by
`t * M' ^ 2 ≤ m ^ 2`, a consequence of `b * M' ^ 16 ≤ m ^ 16`.
This file counts the pairs. The large-level threshold absorbs all
padded branches in `t ^ 32` in the companion field-count estimate.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization

/-- The integer part of the eighth root. -/
def eighthRoot (b : ℕ) : ℕ := Nat.sqrt (Nat.sqrt (Nat.sqrt b))

theorem eighthRoot_pow_le (b : ℕ) : eighthRoot b ^ 8 ≤ b := by
  have h1 := Nat.sqrt_le' b
  have h2 := Nat.sqrt_le' (Nat.sqrt b)
  have h3 := Nat.sqrt_le' (Nat.sqrt (Nat.sqrt b))
  calc
    eighthRoot b ^ 8 = ((Nat.sqrt (Nat.sqrt (Nat.sqrt b)) ^ 2) ^ 2) ^ 2 := by
      unfold eighthRoot; ring
    _ ≤ (Nat.sqrt (Nat.sqrt b) ^ 2) ^ 2 :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left h3 2) 2
    _ ≤ Nat.sqrt b ^ 2 := Nat.pow_le_pow_left h2 2
    _ ≤ b := h1

theorem lt_eighthRoot_succ_pow (b : ℕ) : b < (eighthRoot b + 1) ^ 8 := by
  have h1 : b < (Nat.sqrt b + 1) ^ 2 := Nat.lt_succ_sqrt' b
  have h2 : Nat.sqrt b + 1 ≤ (Nat.sqrt (Nat.sqrt b) + 1) ^ 2 :=
    Nat.lt_succ_sqrt' (Nat.sqrt b)
  have h3 : Nat.sqrt (Nat.sqrt b) + 1 ≤ (Nat.sqrt (Nat.sqrt (Nat.sqrt b)) + 1) ^ 2 :=
    Nat.lt_succ_sqrt' (Nat.sqrt (Nat.sqrt b))
  calc
    b < (Nat.sqrt b + 1) ^ 2 := h1
    _ ≤ ((Nat.sqrt (Nat.sqrt b) + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
    _ ≤ (((Nat.sqrt (Nat.sqrt (Nat.sqrt b)) + 1) ^ 2) ^ 2) ^ 2 :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left h3 2) 2
    _ = (eighthRoot b + 1) ^ 8 := by unfold eighthRoot; ring

theorem two_le_eighthRoot {b : ℕ} (h : 256 ≤ b) : 2 ≤ eighthRoot b := by
  by_contra hlt
  have hle : eighthRoot b + 1 ≤ 2 := by omega
  have hb := lt_eighthRoot_succ_pow b
  have h2 : (eighthRoot b + 1) ^ 8 ≤ 2 ^ 8 := Nat.pow_le_pow_left hle 8
  omega

/-- The square bound of a delayed entry follows from the sixteenth-power saving. -/
theorem eighthRoot_small {b M m : ℕ} (h : b * M ^ 16 ≤ m ^ 16) :
    eighthRoot b * M ^ 2 ≤ m ^ 2 := by
  have h8 : (eighthRoot b * M ^ 2) ^ 8 ≤ (m ^ 2) ^ 8 := by
    calc
      (eighthRoot b * M ^ 2) ^ 8 = eighthRoot b ^ 8 * M ^ 16 := by ring
      _ ≤ b * M ^ 16 := Nat.mul_le_mul_right _ (eighthRoot_pow_le b)
      _ ≤ m ^ 16 := h
      _ = (m ^ 2) ^ 8 := by ring
  exact (Nat.pow_le_pow_iff_left (by decide : (8 : ℕ) ≠ 0)).mp h8

/-- A table on `b ≥ 256` rows has at most `t ^ c` cells for every `c ≥ 32`. -/
theorem eighthRoot_count {b c : ℕ} (h : 256 ≤ b) (hc : 32 ≤ c) :
    b * b ≤ eighthRoot b ^ c := by
  have ht := two_le_eighthRoot h
  have hb := (lt_eighthRoot_succ_pow b).le
  have hsq : eighthRoot b + 1 ≤ eighthRoot b ^ 2 := by nlinarith
  calc
    b * b ≤ (eighthRoot b + 1) ^ 8 * (eighthRoot b + 1) ^ 8 := Nat.mul_le_mul hb hb
    _ = (eighthRoot b + 1) ^ 16 := by ring
    _ ≤ (eighthRoot b ^ 2) ^ 16 := Nat.pow_le_pow_left hsq 16
    _ = eighthRoot b ^ 32 := by ring
    _ ≤ eighthRoot b ^ c := Nat.pow_le_pow_right (by omega) hc

/-- Every large level has at least `256` parents. -/
theorem large_level_rows {s b : ℕ} (hs : 1 ≤ s) (hbig : 2 ^ (largeLevelC * s) ≤ b) :
    256 ≤ b := by
  have h8 : 8 ≤ largeLevelC * s := by
    have : 8 ≤ largeLevelC := by decide
    exact this.trans (Nat.le_mul_of_pos_right _ hs)
  calc
    256 = 2 ^ 8 := by norm_num
    _ ≤ 2 ^ (largeLevelC * s) := Nat.pow_le_pow_right (by decide) h8
    _ ≤ b := hbig

/-- The square bound of a delayed large-level request with the explicit constants
`(batchExpD, batchExpD0, largeLevelC)`. -/
theorem large_level_wide_price {s A B b size m M' : ℕ}
    (hs : 1 ≤ s)
    (hpaid : A * size ^ 2 ≤ 2 ^ (3 * s + 1) * m ^ 2)
    (hB : B ≤ A ^ 2)
    (hb7 : b ^ 7 ≤ B ^ 8)
    (hdim : M' ≤ 2 ^ (batchExpD * s + batchExpD0) * size)
    (hbig : 2 ^ (largeLevelC * s) ≤ b) :
    eighthRoot b * M' ^ 2 ≤ m ^ 2 :=
  eighthRoot_small (batch_large_level_budget hs hpaid hB hb7 hdim hbig)

end GI.Auxiliary.SingleExponential.Components.Synchronization
