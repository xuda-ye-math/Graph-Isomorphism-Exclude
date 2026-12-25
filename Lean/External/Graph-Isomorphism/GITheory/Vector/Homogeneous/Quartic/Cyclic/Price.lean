module

public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Combining the three contributions to the cyclic index

The residual quotient costs a quadratic exponent per simple coordinate.
The scalar and class-two factors cost only a quadratic exponent in the
logarithm of the dimension. The resulting estimate is already cubic in
the sum of the degree and the logarithmic dimension.
-/

namespace GI.Quartic

variable {q d u m : ℕ}

theorem cyclic_price_cubic (hq : q ≤ u ^ 2)
    (hm : m ≤ 2 ^ ((9409*d^2 + Nat.clog 2 (u+1)) * Nat.clog 2 (u+1)) *
      (u * q ^ (Nat.log 2 q + 1))) :
    Nat.clog 2 m ≤ 2^12 * (d + 2 + Nat.clog 2 (u+1))^3 := by
  let r := Nat.clog 2 (u+1)
  have hu : u ≤ 2^r := (Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)
  have hq' : q ≤ 2^(r*2) := by
    rw [Nat.pow_mul]
    exact hq.trans (Nat.pow_le_pow_left hu _)
  have hl : Nat.log 2 q ≤ r*2 := (Nat.log_le_clog 2 q).trans (Nat.clog_le_of_le_pow hq')
  have hp : q ^ (Nat.log 2 q + 1) ≤ (2^(r*2))^(r*2+1) :=
    (Nat.pow_le_pow_left hq' _).trans
      (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (Nat.add_le_add_right hl _))
  have hb : Nat.clog 2 m ≤ (9409*d^2+r)*r + (r+r*2*(r*2+1)) := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.pow_add,Nat.pow_add,Nat.pow_mul 2 (r*2)]
    exact hm.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hu hp))
  change Nat.clog 2 m ≤ 2^12 * (d+2+r)^3
  apply hb.trans
  ring_nf
  omega

theorem cyclic_price (hq : q ≤ u ^ 2)
    (hm : m ≤ 2 ^ ((9409*d^2 + Nat.clog 2 (u+1)) * Nat.clog 2 (u+1)) *
      (u * q ^ (Nat.log 2 q + 1))) :
    Nat.clog 2 m ≤ 2^20 * (d + 2 + Nat.clog 2 (u+1))^4 := by
  exact (cyclic_price_cubic hq hm).trans (Nat.mul_le_mul (by decide)
    (Nat.pow_le_pow_right (by omega) (by decide)))

end GI.Quartic
