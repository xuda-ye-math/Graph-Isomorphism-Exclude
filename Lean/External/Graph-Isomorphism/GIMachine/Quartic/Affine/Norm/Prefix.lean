module

public import GIReduce.Algebra.Finite.Digits

@[expose] public section

/-!
# Streaming the prime digits of a discrete logarithm

The live integer contains the recovered low digits. The remaining
problem is determined by that integer, the input pair and the position.
The comparison used by the digit search has no division, so the same
group multiplication table suffices throughout the loop.
-/

namespace GI.RAM.Quartic.Norm

open GI.FiniteAlgebra

variable {H : Type} [CommGroup H] [DecidableEq H]

def partialLog (r k : ℕ) (g x : H) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let n := partialLog r k g x i
    n + r^i * digit r (k-i-1) (g^(r^i)) (x / g^n)

theorem digit_test (r k : ℕ) (g x y : H) :
    digit r k g (x / y) =
      ((List.range r).find? fun j =>
        decide ((g ^ (r ^ k)) ^ j * y ^ (r ^ k) = x ^ (r ^ k))).getD 0 := by
  unfold digit
  congr 2
  funext j
  rw [decide_eq_decide,div_pow,eq_div_iff_mul_eq']

theorem partial_invariant (r k : ℕ) (g x : H) (i : ℕ) (h : i ≤ k) :
    partialLog r k g x i +
      r^i * digitLog r (k-i) (g^(r^i)) (x / g^(partialLog r k g x i)) =
      digitLog r k g x := by
  induction i with
  | zero => simp [partialLog]
  | succ i ih =>
    let n := partialLog r k g x i
    let j := digit r (k-i-1) (g^(r^i)) (x / g^n)
    have he : x / g^(n + r^i * j) = x / g^n / (g^(r^i))^j := by
      rw [pow_add,pow_mul,div_mul_eq_div_div]
    have e : r^(i+1) = r^i * r := pow_succ _ _
    rw [← ih (by omega),show k-i = k-(i+1)+1 by omega,digitLog]
    change n + r^i * j + r^(i+1) * digitLog r (k-(i+1)) (g^(r^(i+1)))
      (x / g^(n + r^i * j)) =
      n + r^i * (j + r * digitLog r (k-(i+1)) ((g^(r^i))^r) (x / g^n / (g^(r^i))^j))
    rw [he,e,pow_mul,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem partial_last (r k : ℕ) (g x : H) :
    partialLog r k g x k = digitLog r k g x := by
  simpa only [Nat.sub_self,digitLog,Nat.mul_zero,Nat.add_zero] using
    partial_invariant r k g x k le_rfl

theorem digit_lt {r : ℕ} (hr : 0 < r) (k : ℕ) (g x : H) : digit r k g x < r := by
  unfold digit
  cases h : (List.range r).find? _ with
  | none => exact hr
  | some _ => exact List.mem_range.mp (List.mem_of_find?_eq_some h)

theorem partial_lt {r : ℕ} (hr : 0 < r) (k : ℕ) (g x : H) (i : ℕ) :
    partialLog r k g x i < r^i := by
  induction i with
  | zero => simp [partialLog]
  | succ i ih =>
    let j := digit r (k-i-1) (g^(r^i)) (x / g^(partialLog r k g x i))
    have hj : j < r := digit_lt hr _ _ _
    apply lt_of_lt_of_le (Nat.add_lt_add_right ih (r^i * j))
    rw [Nat.add_comm,← Nat.mul_succ,pow_succ]
    exact Nat.mul_le_mul_left _ hj

end GI.RAM.Quartic.Norm
