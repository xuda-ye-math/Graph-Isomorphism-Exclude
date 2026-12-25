module

public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-! # Charging each slot to its own width or minimum index -/

namespace GIE.Positions
variable {a w r j s c : ℕ}

theorem chosen_bound (hj : j ≤ 2^r) (hs : 2^s ≤ w^32) (hw : 2 ≤ w) :
    2 * j^s ≤ w^(32*r+1) := by
  calc 2 * j ^ s
      ≤ w * (2 ^ r) ^ s := Nat.mul_le_mul hw (Nat.pow_le_pow_left hj s)
    _ = w * (2 ^ s) ^ r := by rw [← pow_mul, Nat.mul_comm r s, pow_mul]
    _ ≤ w * (w ^ 32) ^ r := Nat.mul_le_mul_left w (Nat.pow_le_pow_left hs r)
    _ = w ^ (32 * r + 1) := by rw [← pow_mul, ← Nat.pow_succ']

theorem small_bound (ha : 2 ≤ a) (hr : a ≤ 2^r)
    (hx : 2^Nat.clog 2 (a+2) ≤ 2*(a+2)) :
    (2^((Nat.clog 2 (a+2))^2))^c ≤ a^(9*r*c) := by
  have h1 : 2 ^ Nat.clog 2 (a + 2) ≤ a ^ 3 := Nat.le_trans hx <| calc
    2 * (a + 2) ≤ a * (a + a) := Nat.mul_le_mul ha (Nat.add_le_add_left ha a)
    _ = a * (2 * a) := by rw [← Nat.two_mul]
    _ ≤ a * (a * a) := Nat.mul_le_mul_left a (Nat.mul_le_mul_right a ha)
    _ = a ^ 3 := by rw [Nat.pow_succ', Nat.pow_succ', Nat.pow_one]
  have h2 : Nat.clog 2 (a + 2) ≤ 3 * r := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp <| calc
    2 ^ Nat.clog 2 (a + 2) ≤ a ^ 3 := h1
    _ ≤ (2 ^ r) ^ 3 := Nat.pow_le_pow_left hr 3
    _ = 2 ^ (3 * r) := by rw [← pow_mul, Nat.mul_comm]
  calc (2 ^ (Nat.clog 2 (a + 2) ^ 2)) ^ c
      = ((2 ^ Nat.clog 2 (a + 2)) ^ Nat.clog 2 (a + 2)) ^ c := by rw [sq, pow_mul]
    _ ≤ ((a ^ 3) ^ Nat.clog 2 (a + 2)) ^ c :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left h1 _) c
    _ ≤ ((a ^ 3) ^ (3 * r)) ^ c :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_right (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) ha)) h2) c
    _ = a ^ (9 * r * c) := by rw [← pow_mul, ← pow_mul, ← Nat.mul_assoc, ← Nat.mul_assoc]

theorem elementary_bound (hw : 0 < w) (hr : w ≤ 2^r) :
    (w^2)^(Nat.log 2 (w^2)+1) ≤ w^(4*r+2) := by
  have hlog : Nat.log 2 (w ^ 2) ≤ 2 * r := calc
    Nat.log 2 (w ^ 2) ≤ Nat.log 2 ((2 ^ r) ^ 2) := Nat.log_mono_right (Nat.pow_le_pow_left hr 2)
    _ = Nat.log 2 (2 ^ (2 * r)) := by rw [← pow_mul, Nat.mul_comm]
    _ = 2 * r := Nat.log_pow (by decide : 1 < 2) (2 * r)
  calc (w ^ 2) ^ (Nat.log 2 (w ^ 2) + 1)
      ≤ (w ^ 2) ^ (2 * r + 1) := Nat.pow_le_pow_right (Nat.pow_pos hw) (Nat.add_le_add_right hlog 1)
    _ = w ^ (4 * r + 2) := by rw [← pow_mul, Nat.mul_add, ← Nat.mul_assoc]

end GIE.Positions
