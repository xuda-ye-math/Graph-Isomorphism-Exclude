module

public import GITheory.Group.Blocks
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Numerical estimates for primitive group orders

For n points, let h be the binary length of n. We use two independent
h-colorings. Three times h cubed independent witness pairs suffice to
hit every required color for every pair of points. At large degrees an
elementary fourth-root estimate supplies this many witnesses.
-/

namespace GI.Primitive

def height (n : ℕ) : ℕ := Nat.log 2 n + 1

def trials (n : ℕ) : ℕ := (height n * height n) * (3 * height n)

theorem height_pos (n : ℕ) : 0 < height n := Nat.succ_pos _

theorem height_bound (n : ℕ) : n < 2 ^ height n :=
  Nat.lt_pow_succ_log_self (by decide) _

private theorem growth {m : ℕ} (hm : 96 ≤ m) : (m + 1)^12 ≤ 2 * m^12 := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 24^12)
  rw [← mul_pow]
  have h := Nat.pow_le_pow_left (show 24 * (m + 1) ≤ 25 * m by omega) 12
  rw [mul_pow 25] at h
  exact h.trans ((Nat.mul_le_mul_right _ (by decide : 25^12 ≤ 2 * 24^12)).trans
    (by rw [mul_comm 2, mul_assoc]))

private theorem growth_bound {k : ℕ} (hk : 96 ≤ k) :
    (513 * 81) * (k + 1)^12 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ' 2 k]
    refine (Nat.mul_le_mul_left _ (growth (m := k+1) (by omega))).trans ?_
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ ih

theorem trials_bound {n d : ℕ} (hn : 2^96 < n) (hd : n ≤ 513 * d^4) : trials n ≤ d := by
  have h := growth_bound (Nat.le_log_of_pow_le (by decide) hn.le)
  have hn' : n ≠ 0 := by omega
  have ht : 513 * (trials n)^4 ≤ 513 * d^4 := by
    calc
      _ = (513 * 81) * (Nat.log 2 n + 1)^12 := by unfold trials height; ring
      _ ≤ 2^(Nat.log 2 n) := h
      _ ≤ n := Nat.pow_log_le_self _ hn'
      _ ≤ _ := hd
  exact (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    (Nat.le_of_mul_le_mul_left ht (by decide))

theorem trials_of_linear {n d : ℕ} (hn : 2^96 < n) (hd : n ≤ 8*d) : trials n ≤ d := by
  apply trials_bound hn
  have hd' : d ≤ d^4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < d by omega) (by decide : 1 ≤ 4)
  omega

private theorem binomial_bound (a k : ℕ) : (a + k) * a^k ≤ a * (a + 1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ← mul_assoc a ((a+1)^k)]
    calc
      _ = ((a + (k+1)) * a) * a^k := by ring
      _ ≤ ((a+k) * (a+1)) * a^k := Nat.mul_le_mul_right _
        (by rw [← add_assoc, add_mul, one_mul, mul_add, mul_one]; omega)
      _ = ((a+k) * a^k) * (a+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

theorem miss_half {q : ℕ} (hq : 0 < q) : 2 * (q-1)^q ≤ q^q := by
  cases q with
  | zero => omega
  | succ a =>
    rw [Nat.add_sub_cancel]
    by_cases ha : a = 0
    · subst a; decide
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero ha)
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (show a * 2 ≤ a + (a+1) by omega)).trans
      (binomial_bound a (a+1))

theorem miss_many {n k : ℕ} (hk : trials n ≤ k) (hn : k ≤ n) :
    let h := height n
    let q := h * h
    2^(3*h) * ((q-1)^k * q^(n-k)) ≤ q^n := by
  let h := height n
  let q := h * h
  have hq : 0 < q := Nat.mul_pos (height_pos _) (height_pos _)
  have he : 2^(3*h) * (q-1)^(trials n) ≤ q^(trials n) := by
    have ht := Nat.pow_le_pow_left (miss_half hq) (3*h)
    rw [mul_pow, ← pow_mul, ← pow_mul] at ht
    exact ht
  have ha : 2^(3*h) * (q-1)^k ≤ q^k := by
    conv => lhs; rhs; arg 2; rw [← Nat.add_sub_of_le hk]
    rw [pow_add, ← mul_assoc]
    exact (Nat.mul_le_mul he (Nat.pow_le_pow_left (Nat.sub_le q 1) (k - trials n))).trans
      (by rw [← pow_add, Nat.add_sub_of_le hk])
  change 2^(3*h) * ((q-1)^k * q^(n-k)) ≤ q^n
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ ha).trans (by rw [← pow_add, Nat.add_sub_of_le hn])

theorem event_bound (n : ℕ) : (n * n) * height n < 2^(3 * height n) := by
  have h := height_bound n
  have hh : height n < 2^(height n) := Nat.lt_two_pow_self
  rw [pow_mul', pow_succ, pow_two]
  exact Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul h.le h.le) hh
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

end GI.Primitive
