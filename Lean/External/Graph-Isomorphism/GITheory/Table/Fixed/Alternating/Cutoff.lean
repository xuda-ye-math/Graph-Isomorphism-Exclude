module

public import GITheory.Table.Fixed.Alternating.Core

@[expose] public section

/-!
# An absolute polynomial cutoff for listing

The comparison is performed with the order of the maximal subgroup.
The very large constant below is used only for the proof of the
uniform bound. It is never raised to a power in the search itself.
-/

namespace GI.Tables.Fixed.Recognition

def cutoff : ℕ := 2 ^ 780

def listingBound (k n : ℕ) := (k + 2) ^ cutoff + (2 * n) ^ 4

theorem listingBound_mono {k l n : ℕ} (h : k ≤ l) :
    listingBound k n ≤ listingBound l n :=
  Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.add_le_add_right h _) _) _

theorem half_square (v : ℕ) : (v / 2).factorial ^ 2 ≤ v.factorial := by
  rw [sq]
  exact Nat.le_of_dvd (Nat.factorial_pos v)
    ((Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans
      (Nat.factorial_dvd_factorial (by omega)))

theorem power_le_factorial {v c : ℕ} (hc : Nat.succ 776 ≤ c) (hv : 2 ^ c ≤ v) :
    (2 ^ (97 * v)) ^ 4 ≤ v.factorial := by
  have h : 2 ^ 776 ≤ v / 2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [← pow_succ]
    apply le_trans _ hv
    apply Nat.pow_le_pow_right (by decide)
    exact hc
  calc
    _ = 2 ^ (97 * v * 4) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (776 * (v - v / 2)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2 ^ 776) ^ (v - v / 2) := pow_mul _ _ _
    _ ≤ (v / 2) ^ (v - v / 2) := Nat.pow_le_pow_left h _
    _ ≤ _ := (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans
      (Nat.factorial_mul_pow_sub_le_factorial (by omega : v / 2 ≤ v))

theorem fourth_power {v : ℕ} (hv : cutoff ≤ v) :
    limit v ^ 4 ≤ v.factorial ^ 3 := by
  rw [limit,mul_pow,show 4 = 2 * 2 from rfl,pow_mul (v / 2).factorial,
    show 3 = 2 + 1 from rfl,pow_succ v.factorial]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (half_square v) 2) (power_le_factorial (c := 780) (by decide) hv)

theorem listing {v k n : ℕ} (hv : v ≤ k) (hs : v.factorial ≤ 2 * n * limit v) :
    v.factorial ≤ listingBound k n := by
  by_cases hl : cutoff ≤ v
  · apply le_trans _ (Nat.le_add_left _ _)
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 3) (Nat.factorial_pos v))
    rw [← pow_succ' v.factorial]
    apply (Nat.pow_le_pow_left hs 4).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (fourth_power hl)
  apply le_trans _ (Nat.le_add_right _ _)
  exact (Nat.factorial_le_pow v).trans ((Nat.pow_le_pow_left (by omega : v ≤ k + 2) _).trans
    (Nat.pow_le_pow_right (by omega) (le_of_not_ge hl)))

end GI.Tables.Fixed.Recognition
