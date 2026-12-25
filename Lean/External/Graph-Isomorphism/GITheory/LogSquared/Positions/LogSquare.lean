module

public import GITheory.Algebra.Finite.LinearAction

@[expose] public section

/-!
# Integer arithmetic for fourteen trials over a field with at least three elements
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module


namespace Trial

theorem quartic_log (k : ℕ) (hk : 9 ≤ k) : (k+1)^4 ≤ 25*2^k := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h := Nat.pow_le_pow_left (show 10*(k+1+1) ≤ 11*(k+1) by omega) 4
    rw [mul_pow,mul_pow] at h
    rw [pow_succ 2]
    linarith only [h,ih,Nat.zero_le (2^k)]

theorem log_price {m k : ℕ} (hm : 15 ≤ m) (h : 2^k ≤ m^2) :
    8*(k+1)^2 + 24 ≤ 42*m := by
  rcases lt_trichotomy k 8 with hk|rfl|hk
  · have := Nat.pow_le_pow_left (show k+1 ≤ 8 by omega) 2
    omega
  · have : 16 ≤ m := by nlinarith
    omega
  have he : (k+1)^2 ≤ 5*m := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Nat.zero_le _)
    rw [← pow_mul,mul_pow]
    exact (quartic_log k hk).trans (Nat.mul_le_mul_left 25 h)
  omega

theorem order_price {q d m : ℕ} (hq : 3 ≤ q) (hm : 15 ≤ m) (hd : 0 < d)
    (hle : d ≤ m^2) : (q^2*d^(Nat.log 2 d + 1))^4 ≤ (q^m)^14 := by
  let k := Nat.log 2 d
  have hk : 2^k ≤ m^2 := (Nat.pow_log_le_self 2 hd.ne').trans hle
  have hb := log_price hm hk
  have he : d ≤ 2^(k+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) d).le
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (Nat.zero_le _)
  calc
    _ ≤ ((q^2 * (2^(k+1))^(k+1))^4)^3 :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)) _) _
    _ = q^24 * (2^3)^(4*(k+1)^2) := by
      rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_mul]
      congr 2; ring
    _ ≤ q^24 * (q^2)^(4*(k+1)^2) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (show 2^3 ≤ q^2 from (by decide : 2^3 ≤ 3^2).trans (Nat.pow_le_pow_left hq _)) _)
    _ ≤ _ := by
      rw [← pow_mul,← pow_add,← pow_mul,← pow_mul]
      apply Nat.pow_le_pow_right (by omega)
      omega

end Trial

end GI.LogSquared.Positions
end

