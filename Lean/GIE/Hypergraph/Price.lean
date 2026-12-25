module

public import GIE.Graphs.Threshold

@[expose] public section

/-! # Isolating the vertex factor from all multiplicities -/

namespace GIE.Hypergraph

theorem cube (n : ℕ) : max 5 n + 2 ≤ (n+2)^3 := by
  have h : (n + 2) ^ 3 = n ^ 3 + 6 * n ^ 2 + 12 * n + 8 := by ring
  omega

theorem scale (n m b : ℕ) (h : 1 ≤ Nat.clog 2 (n+2)) :
    (m+2)^b ≤ 2^(b*(Nat.clog 2 (n+2))^2) * (m+1)^b := by
  calc (m + 2) ^ b
      ≤ (2 * (m + 1)) ^ b := Nat.pow_le_pow_left (by omega) b
    _ = 2 ^ b * (m + 1) ^ b := Nat.mul_pow 2 (m + 1) b
    _ ≤ 2 ^ (b * (Nat.clog 2 (n + 2)) ^ 2) * (m + 1) ^ b :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega)
          (Nat.le_mul_of_pos_right b (Nat.pow_le_pow_left h 2)))

theorem ceilings (n : ℕ) : 1 ≤ Nat.clog 2 (n+2) := by
  have hle := Nat.le_pow_clog (by omega : 1 < 2) (n + 2)
  cases hc : Nat.clog 2 (n + 2) with
  | zero => rw [hc] at hle; omega
  | succ k => omega

theorem absorb (a b k x y : ℕ) (h : x ≤ k*y) :
    a * x^2 + b * y^2 ≤ (a*k^2+b)*y^2 := by
  calc a * x ^ 2 + b * y ^ 2
      ≤ a * (k * y) ^ 2 + b * y ^ 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left a (Nat.pow_le_pow_left h 2)) _
    _ = (a * k ^ 2 + b) * y ^ 2 := by ring

def price (a b n m : ℕ) := 2^(a*(Nat.clog 2 (n+2))^2) * (m+1)^b

theorem convert (a b n m : ℕ) :
    GI.LogSquaredBudget a b m (max 5 n) ≤ price (a*3^2+b) b n m := by
  unfold GI.LogSquaredBudget price
  apply (Nat.mul_le_mul_left _ (scale n m b (ceilings n))).trans
  rw [← mul_assoc,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (absorb _ _ _ _ _ (Threshold.clog_power _ _ _ (cube n))))

end GIE.Hypergraph
