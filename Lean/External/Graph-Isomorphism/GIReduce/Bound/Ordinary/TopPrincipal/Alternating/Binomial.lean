module

public import GITheory.Abelian.Letters.Binomial
public import Mathlib.Data.Nat.Choose.Central

@[expose] public section

/-!
# The cost of a retained set

An active six-letter block costs one bit and one choice among
the blocks. If sixteen times the number of active blocks covers
all letters, it is cheaper to keep the whole set. Otherwise the
binomial comparison below converts the block count into the full
label count with exponent sixteen.
-/

namespace GI.Vector.Coordinates.Alternating

open GI.Abelian.Letters

theorem doubling (k : ℕ) : 2^k ≤ (2*k).choose k := by
  change 2^k ≤ Nat.centralBinom k
  induction k with
  | zero => simp
  | succ k ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
    rw [Nat.succ_mul_centralBinom_succ,pow_succ]
    calc
      _ = (2 * (k+1)) * 2^k := by rw [Nat.succ_eq_add_one]; ring
      _ ≤ _ := Nat.mul_le_mul (by omega) ih

theorem scale {n k : ℕ} (h : 16*k < n) :
    n.choose k ≤ 10^k * (n/6).choose k := by
  have he : n ≤ 10 * (n/6+1-k) := by omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos k)
  rw [← Nat.descFactorial_eq_factorial_mul_choose,Nat.mul_left_comm k.factorial,
    ← Nat.descFactorial_eq_factorial_mul_choose]
  refine (Nat.descFactorial_le_pow _ _).trans ((Nat.pow_le_pow_left he _).trans ?_)
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)

theorem sparse {n k : ℕ} (h : 16*k < n) :
    2^(6*k) * n.choose (6*k) ≤ ((n/6).choose k * 2^k)^16 := by
  let c := (n/6).choose k
  have hc : 2^k ≤ c := (doubling k).trans (Nat.choose_le_choose _ (by omega))
  calc
    _ ≤ 2^(6*k) * (10^k * c)^6 :=
      Nat.mul_le_mul_left _ ((choose_mul_le _ _ _).trans (Nat.pow_le_pow_left (scale h) _))
    _ = c^6 * (20^6)^k := by
      rw [mul_pow,← pow_mul,Nat.mul_comm k 6,← pow_mul,← mul_assoc,← mul_pow]
      exact Nat.mul_comm _ _
    _ ≤ c^6 * (2^26)^k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = c^6 * ((2^k)^10 * (2^k)^16) := by
      rw [← pow_mul,Nat.mul_comm 26 k,pow_mul,← pow_add]
    _ ≤ c^6 * (c^10 * (2^k)^16) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _))
    _ = _ := by rw [mul_pow,← mul_assoc,← pow_add]

theorem dense {n k : ℕ} (hk : k ≤ n/6) (h : n ≤ 16*k) :
    2^n * n.choose n ≤ ((n/6).choose k * 2^k)^16 := by
  rw [Nat.choose_self,mul_one]
  refine (Nat.pow_le_pow_right (by decide) h).trans ?_
  rw [Nat.mul_comm 16 k,pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (Nat.choose_pos hk)) _

end GI.Vector.Coordinates.Alternating
