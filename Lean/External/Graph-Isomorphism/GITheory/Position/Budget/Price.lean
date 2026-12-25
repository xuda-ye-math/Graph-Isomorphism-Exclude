module

public import GITheory.Position.Budget.Calls
public import GITheory.Bound.Cost.Scale

@[expose] public section

/-!
# Charging mixed tests in the three recursive applications

All exponents count row pairs and one recursive call per target
coset. The remaining local work is accounted for separately.
-/

namespace GI.Position.BudgetTest

open Primitive Splitting

def quartic := 3 * coefficient + 5

/-- The mixed term is absorbed by a square in t and a fourth power
in the bit length of the domain size. -/
theorem charge_le (n t : ℕ) : charge n t ≤ 3*(t+1)^2 + quartic * (height n)^4 := by
  let h := height n
  have hp : 0 < h := height_pos _
  have hm : 3*h*(t+1) ≤ 2*(t+1)^2 + 2*h^2 := by nlinarith [sq_nonneg ((t:ℤ)+1-h)]
  have h1 : h ≤ h^4 := Nat.le_self_pow (by decide) _
  have h2 : h^2 ≤ h^4 := Nat.pow_le_pow_right hp (by decide)
  change 3*(h*(t+(1+(coefficient*h^3+1))))+t*(t+1) ≤ 3*(t+1)^2+(3*coefficient+5)*h^4
  nlinarith [Nat.mul_le_mul_right (t+1) (Nat.le_succ t)]

theorem height_power {t : ℕ} (ht : 0 < t) (k : ℕ) :
    (height t)^k ≤ 2^(k^2) * t :=
  (Binary.polynomial_le _ k).trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 ht.ne'))

theorem height_of_lt {n m : ℕ} (hm : 0 < m) (hn : n < 2^m) : height n ≤ m := by
  by_cases h : n = 0
  · simpa [height,h] using (show 1 ≤ m from hm)
  exact Nat.log_lt_of_lt_pow h hn

theorem height_mono {a b : ℕ} (h : a ≤ b) : height a ≤ height b :=
  Nat.add_le_add_right (Nat.log_mono_right h) _

def localConstant := 12 + quartic * (2^4 * (2^(2^2))^2)

/-- In the local recursion the batch has at most t² + t positions. -/
theorem local_price {n t : ℕ} (ht : 0 < t) (hn : n ≤ t^2+t) :
    charge n t ≤ localConstant * t^2 := by
  have hh : height n ≤ 2 * height t := by
    apply height_of_lt (by have := height_pos t; omega)
    rw [two_mul,pow_add]
    exact lt_of_le_of_lt (hn.trans_eq (by ring : t^2+t = t*(t+1)))
      (Nat.mul_lt_mul_of_lt_of_le (height_bound t) (height_bound t) (by positivity))
  have he : (height n)^4 ≤ 2^4 * (2^(2^2))^2 * t^2 := by
    refine (Nat.pow_le_pow_left hh _).trans ?_
    rw [mul_pow, mul_assoc]
    apply Nat.mul_le_mul_left
    rw [← mul_pow]
    simpa only [← pow_mul] using Nat.pow_le_pow_left (height_power ht 2) 2
  refine (charge_le _ _).trans ?_
  unfold localConstant
  rw [add_mul, mul_assoc quartic]
  exact Nat.add_le_add (by nlinarith) (Nat.mul_le_mul_left _ he)

def alternatingConstant := (12 + quartic) * 2^(5^2)

/-- All t levels combined still cost an exponent linear in s for
alternating transport with t the binary length of s. -/
theorem alternating_price {n s : ℕ} (hs : 0 < s) (hn : n ≤ s) :
    height s * charge n (height s) ≤ alternatingConstant * s := by
  let t := height s
  have ht : 0 < t := height_pos _
  have h1 : 3*(t+1)^2 ≤ 12*t^4 :=
    (show 3*(t+1)^2 ≤ 12*t^2 by nlinarith).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht (by decide)))
  have h2 := Nat.pow_le_pow_left (height_mono hn) 4
  have hc : charge n t ≤ (12+quartic) * t^4 := by
    rw [add_mul]
    exact (charge_le n t).trans (Nat.add_le_add h1 (Nat.mul_le_mul_left _ h2))
  refine (Nat.mul_le_mul_left t hc).trans ?_
  unfold alternatingConstant
  rw [mul_left_comm, ← pow_succ',mul_assoc]
  exact Nat.mul_le_mul_left _ (height_power hs 5)

def vectorConstant := 3*100001^2 + quartic * 11^4

/-- The vector recursion retains its fourth-power exponent. -/
theorem vector_price {n t d r : ℕ} (hr : 0 < r) (hd : d ≤ 2^r)
    (hn : n ≤ d^10) (ht : t ≤ 100000*r^2) :
    charge n t ≤ vectorConstant * r^4 := by
  have hh : height n ≤ 11*r := by
    apply height_of_lt (by omega)
    refine lt_of_le_of_lt (hn.trans (Nat.pow_le_pow_left hd _)) ?_
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have h1 : (t+1)^2 ≤ 100001^2 * r^4 := by
    have ht' : t+1 ≤ 100001*r^2 := by
      have : 0 < r^2 := by positivity
      omega
    simpa only [mul_pow,← pow_mul] using Nat.pow_le_pow_left ht' 2
  have h2 : (height n)^4 ≤ 11^4 * r^4 := by
    simpa only [mul_pow] using Nat.pow_le_pow_left hh 4
  unfold vectorConstant
  rw [add_mul,mul_assoc,mul_assoc quartic]
  exact (charge_le n t).trans (Nat.add_le_add (Nat.mul_le_mul_left _ h1)
    (Nat.mul_le_mul_left _ h2))

end GI.Position.BudgetTest
