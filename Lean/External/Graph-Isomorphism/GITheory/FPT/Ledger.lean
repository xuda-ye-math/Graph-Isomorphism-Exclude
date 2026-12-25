module

public import GITheory.FPT.Scale

@[expose] public section

/-!
# Absolute coefficients for preliminary calls

The estimate for outer automorphism groups controls the total mass of a
preliminary ordinary call. Its multiplier is fixed by the catalog. The
corresponding fourth moment and the credit per rank drop acquire four
copies of the binary exponent. A mixed transition needs two copies.
-/

noncomputable section

namespace GI.CFSG.Scale

def window : ℕ := 2^36 * factor
def ledger : ℕ := 2^48 * factor
def massGrowth : ℕ := 2^49 * factor
def weightGrowth : ℕ := 2^50 * factor
def coverGrowth : ℕ := 2^51 * factor

def branchBits : ℕ := 195 + 4 * shift
def creditBits : ℕ := 198 + 4 * shift
def mixedBits : ℕ := 101 + 2 * shift

theorem outer_window : outerPower ≤ window := by
  have := outerPower_le
  unfold window
  omega

theorem ledger_ge : 2^48 ≤ ledger := Nat.le_mul_of_pos_right _ factor_pos

theorem ledger_eq : ledger = 2 ^ (48 + shift) := by
  rw [ledger, factor, pow_add]

theorem ledger_triple {c : ℕ} (hc : c ≤ window) : 3 * (291 + 4*c) ≤ ledger := by
  have := factor_pos
  unfold window at hc
  unfold ledger
  omega

theorem ledger_double {c : ℕ} (hc : c ≤ window) : 2 * (291 + 4*c) ≤ ledger := by
  have := ledger_triple hc
  omega

theorem ledger_le_growth : ledger ≤ massGrowth := by
  unfold ledger massGrowth
  omega

theorem massGrowth_ge : 2^49 ≤ massGrowth := Nat.le_mul_of_pos_right _ factor_pos

theorem weightGrowth_eq : 2 * massGrowth = weightGrowth := by
  unfold massGrowth weightGrowth
  omega

theorem coverGrowth_eq : 2 * weightGrowth = coverGrowth := by
  unfold weightGrowth coverGrowth
  omega

theorem growth_square : 2 * weightGrowth ^ 2 = 2 ^ mixedBits := by
  rw [weightGrowth, factor, mul_pow, ← pow_mul, ← pow_mul, ← pow_add, ← pow_succ',
    mixedBits]
  congr 1
  omega

theorem ledger_fourth : 8 * ledger ^ 4 = 2 ^ branchBits := by
  rw [ledger_eq, ← pow_mul, show (8:ℕ) = 2^3 by decide, ← pow_add, branchBits]
  congr 1
  omega

theorem branch_credit : 8 * 2 ^ branchBits = 2 ^ creditBits := by
  rw [show (8:ℕ) = 2^3 by decide, ← pow_add, branchBits, creditBits]
  congr 1
  omega

end GI.CFSG.Scale
