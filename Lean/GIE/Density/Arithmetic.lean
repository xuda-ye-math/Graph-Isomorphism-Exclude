module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Integer thresholds for the two dense contractions -/

namespace GIE.Density

variable {k n m r a b c d z w : ℕ}

theorem first_cut (h : c < 128*k) (sizes : a + b = n + c)
    (cover : m ≤ r + w) (dense : 512*k*n < m + 512*k*(128*k))
    (left : r + 512*k*(128*k) ≤ 512*k*a)
    (right : w + 512*k*(128*k) ≤ 512*k*b) : False := by
  have hs : 512*k*(a + b) = 512*k*(n + c) := congrArg (512*k * ·) sizes
  simp only [Nat.mul_add] at hs
  have hc : 512*k*c ≤ 512*k*(128*k) := Nat.mul_le_mul_left (512*k) (Nat.le_of_lt h)
  linarith

theorem second_floor (hn : 8*k ≤ n)
    (low : 32*k*n ≤ m + 192*k^2) (high : m < n*n) : 8*k < n := by
  by_contra h
  have heq : n = 8*k := by omega
  subst heq
  nlinarith

theorem first_ceil (hk : 0 < k)
    (e : d*n ≤ 64*k*n+z) (u : z < 2*n) : d ≤ 65*k := by
  by_contra h
  have hd : (65*k + 1)*n ≤ d*n := Nat.mul_le_mul_right n (by omega)
  nlinarith

theorem second_ceil (hk : 0 < k) (hn : 0 < n) (size : n ≤ 65*k)
    (e : d*n + 192*k^2 ≤ 32*k*n+z) : d < 30*k + z := by
  by_contra h
  have hd : (30*k + z)*n ≤ d*n := Nat.mul_le_mul_right n (by omega)
  have hz : z ≤ z*n := Nat.le_mul_of_pos_right z hn
  nlinarith

theorem first_floor (hn : 256*k ≤ n)
    (low : 512*k*n < m + 512*k*(128*k)) (high : m < n*n) : 256*k < n := by
  by_contra h
  have heq : n = 256*k := by omega
  subst heq
  nlinarith

end GIE.Density
