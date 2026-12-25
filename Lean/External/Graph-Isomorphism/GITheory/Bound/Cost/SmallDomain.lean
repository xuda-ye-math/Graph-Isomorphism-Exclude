module

public import GITheory.Bound.Cost.Scale
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The range of elementary enumeration

The safe test is an integer inequality. It is sufficient, not necessary,
for the factorial to fit inside the elementary exponential scale. The
opposite estimate at the full small-domain threshold explains the need
for the remaining G3 service.
-/

namespace GI.Faithful.Enumeration

def affordable (d s : ℕ) : Prop := s * Nat.clog 2 (s + 2) ≤ d

instance (d s : ℕ) : Decidable (affordable d s) := inferInstanceAs (Decidable (_ ≤ _))

variable {s d : ℕ}

theorem degree_le (h : affordable d s) : s ≤ d :=
  le_trans (Nat.le_mul_of_pos_right _ (Nat.clog_pos (by decide : 1 < 2)
    (by omega : 1 < s + 2))) h

theorem factorial_le (h : affordable d s) : s.factorial ≤ 2 ^ d := by
  calc
    s.factorial ≤ s ^ s := Nat.factorial_le_pow _
    _ ≤ (2 ^ Nat.clog 2 (s + 2)) ^ s :=
      Nat.pow_le_pow_left (le_trans (Nat.le_add_right s 2) (Nat.le_pow_clog (by decide) _)) _
    _ = 2 ^ (s * Nat.clog 2 (s + 2)) := by rw [← Nat.pow_mul, Nat.mul_comm]
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) h

theorem degree_square (h : affordable d s) (hd : 5 ≤ d) : s ^ 2 ≤ 2 ^ d := by
  apply le_trans (Nat.pow_le_pow_left (degree_le h) 2)
  clear h
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have he : (n + 1) ^ 2 + ((n - 2) ^ 2 + 2 * (n - 2)) = 2 * n ^ 2 + 1 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
      rw [hk, Nat.add_sub_cancel_left]
      ring
    have hk := Nat.mul_le_mul_left 2 ih
    rw [Nat.pow_succ 2 n]
    omega

theorem base_le (h : affordable d s) (hd : 5 ≤ d) : s + 2 ≤ 2 ^ d := by
  have hs := degree_le h
  have h₂ := degree_square (d := d) h hd
  have hd' : 32 ≤ 2 ^ d := Nat.pow_le_pow_right (show 0 < 2 by decide) hd
  rcases le_or_gt s 1 with he | he
  · omega
  · have hm := Nat.mul_le_mul_left s he
    rw [Nat.pow_two] at h₂
    omega

theorem factorial_ge (n : ℕ) : 2 ^ n ≤ (n + 1).factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ', Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

theorem threshold_cubic (hd : 5 ≤ d) : (d + 2) ^ 3 ≤ (Scales.mk d).P := by
  let sc := Scales.mk d
  have hr : 3 ≤ sc.r := by
    apply Nat.lt_clog_iff_pow_lt (show 1 < 2 by decide) |>.mpr
    change 2 ^ 2 < d + 2
    omega
  calc
    _ ≤ (2 ^ sc.r) ^ 3 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
    _ = 2 ^ (sc.r * 3) := (Nat.pow_mul _ _ _).symm
    _ ≤ 2 ^ (sc.r ^ 2) := Nat.pow_le_pow_right (by decide) (by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul_left _ hr)

/-- Even the number of permutations at the threshold eventually exceeds
each fixed power of the mixed-work scale. This rules out paying for a full
factorial scan merely from the small-domain guard. -/
theorem near_threshold_factorial_gt (a : ℕ) (hd : 5 ≤ d) (ha : a ≤ d)
    (hs : (Scales.mk d).P ≤ s + 2) :
    (Scales.mk d).F ^ a < s.factorial := by
  have hl : loglogUp d ≤ d + 6 := by
    have h₁ := Nat.log_le_self 2 (d + 4)
    have h₂ := Nat.log_le_self 2 (1 + Nat.log 2 (d + 4))
    unfold loglogUp
    omega
  have ht : d * loglogUp d * a + 2 ≤ s := by
    have h₁ := Nat.mul_le_mul (Nat.mul_le_mul_left d hl) ha
    have h₂ : (d + 2) ^ 3 = d * (d + 6) * d + (12 * d + 8) := by ring
    have h₃ := threshold_cubic hd
    omega
  change (2 ^ (d * loglogUp d)) ^ a < _
  rw [← Nat.pow_mul]
  exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
      (le_trans (factorial_ge _) (Nat.factorial_le ht))

theorem threshold_factorial_gt (a : ℕ) (hd : 5 ≤ d) (ha : a ≤ d) :
    (Scales.mk d).F ^ a < (Scales.mk d).P.factorial :=
  near_threshold_factorial_gt a hd ha (Nat.le_add_right _ _)

/-- In particular the endpoint *passing* the direct guard suffices. -/
theorem direct_factorial_gt (a : ℕ) (hd : 5 ≤ d) (ha : a ≤ d) :
    let s := (Scales.mk d).P - 2
    s + 2 ≤ (Scales.mk d).P ∧ (Scales.mk d).F ^ a < s.factorial := by
  have he := Nat.sub_add_cancel (Scales.mk d).two_le_P
  exact ⟨he.le, near_threshold_factorial_gt a hd ha he.ge⟩

end GI.Faithful.Enumeration
