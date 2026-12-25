module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Ring.Nat

@[expose] public section

/-!
# Reserving one step for a translated orbit entry

An ordinary comparison of dimension M has charge 8M. An orbit entry
is normalized on the inherited forest before it is converted to a
comparison of dimension at most r. The intermediate charge pays for
that conversion and still leaves the required sixteenth-power saving.
-/

namespace GI.Auxiliary.SingleExponential.Recursion.Delay

def width (M r : ℕ) := Nat.sqrt (M * r)
def charge (M r : ℕ) := 8 * width M r + 1

variable {t M r : ℕ}

theorem fits (ht : 2 ≤ t) (h : t * r ^ 2 ≤ M ^ 2) :
    8 * r < charge M r := by
  have hsq : r ^ 2 ≤ M ^ 2 :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < t)).trans h
  have hr : r ≤ M := Nat.le_of_not_gt fun hn =>
    (Nat.pow_lt_pow_left hn (by decide : (2 : ℕ) ≠ 0)).not_ge hsq
  have : r ≤ width M r := Nat.le_sqrt.mpr (Nat.mul_le_mul_right r hr)
  unfold charge
  omega

theorem storage (M : ℕ) (hr : 0 < r) : M < charge M r ^ 2 := by
  have h : M < (width M r + 1) ^ 2 :=
    (Nat.le_mul_of_pos_right M hr).trans_lt (Nat.lt_succ_sqrt' _)
  exact h.trans_le (Nat.pow_le_pow_left (by unfold charge; omega) 2)

theorem saving (ht : 2 ≤ t) (hr : 0 < r) (h : t * r ^ 2 ≤ M ^ 2) :
    t * charge M r ^ 16 ≤ (8 * M) ^ 16 := by
  have pos := fits ht h
  have hc : charge M r ≤ 9 * width M r := by unfold charge at *; omega
  have hw : width M r ^ 2 ≤ M * r := Nat.le_sqrt'.mp le_rfl
  have hs : t * width M r ^ 4 ≤ M ^ 4 := by
    calc
      _ = t * (width M r ^ 2) ^ 2 := by ring
      _ ≤ t * (M * r) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 2)
      _ = (t * r ^ 2) * M ^ 2 := by ring
      _ ≤ M ^ 2 * M ^ 2 := Nat.mul_le_mul_right _ h
      _ = M ^ 4 := by ring
  have ha : 9 ^ 16 ≤ 8 ^ 16 * t ^ 3 :=
    le_trans (by decide : 9 ^ 16 ≤ 8 ^ 16 * 2 ^ 3)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 3))
  calc
    _ ≤ t * (9 * width M r) ^ 16 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc 16)
    _ = 9 ^ 16 * (t * width M r ^ 16) := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ (8 ^ 16 * t ^ 3) * (t * width M r ^ 16) := Nat.mul_le_mul_right _ ha
    _ = 8 ^ 16 * (t * width M r ^ 4) ^ 4 := by ring
    _ ≤ 8 ^ 16 * (M ^ 4) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 4)
    _ = (8 * M) ^ 16 := by ring

end GI.Auxiliary.SingleExponential.Recursion.Delay
