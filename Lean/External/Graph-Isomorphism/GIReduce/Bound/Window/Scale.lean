module

public import GIReduce.Bound.Window.Dimensions

@[expose] public section

/-!
# Absorbing the quasipolynomial string cost into the direct price

On the square of a domain of size at most P^(k+1), the exponent of
the binary string search is at most a constant times r^16, where
r is the rounded binary logarithm of d+2. This costs a fixed power
of W uniformly in the direct degree parameter, including an inflated
one. No classification or logarithmic asymptotics are needed.
-/

namespace GI.Faithful.Window

open GI.Tables

variable {d k : ℕ} (x : Input d) (hs : x.degree ≤ ceiling d k)

def orderExponent (k : ℕ) := (k+1)*2

def sizeExponent (k : ℕ) := 64 * (max 4 (orderExponent k) + 1)

def searchExponent (k c : ℕ) := c * (2^(16^2)*4) * (orderExponent k+1)^8

include hs

theorem domain_power : (task x).n ≤ (Scales.mk d).P ^ orderExponent k := by
  rw [orderExponent,pow_mul,sq]
  exact Nat.mul_le_mul hs hs

theorem size_power (hd : 5 ≤ d) : (task x).size ≤ (Scales.mk d).W^sizeExponent k := by
  let C := Scales.mk d
  have h := Size.plus C.two_le_P (Nat.pow_le_pow_left C.two_le_P 4) (domain_power x hs)
  rw [sizeExponent,pow_mul]
  exact h.trans (Nat.pow_le_pow_left (C.P_le_W_pow (by change 2 ≤ d; omega)) _)

theorem log_bound :
    Nat.log 2 (task x).n + 1 ≤ (Scales.mk d).r ^ 2 * (orderExponent k+1) := by
  have h := Nat.log_mono_right (b := 2) (domain_power x hs)
  rw [Scales.P,← pow_mul,Nat.log_pow (by decide : 1 < 2)] at h
  rw [Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add h (Nat.one_le_pow _ _ (Scales.mk d).r_pos)

theorem search_bound (hd : 5 ≤ d) (c : ℕ) :
    2^(c*(Nat.log 2 (task x).n + 1)^8) ≤ (Scales.mk d).W^searchExponent k c := by
  rw [searchExponent,Scales.W,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have ht := Nat.pow_le_pow_left (log_bound x hs) 8
  rw [mul_pow,← pow_mul] at ht
  have hh := ht.trans (Nat.mul_le_mul_right _ ((Scales.mk d).r_pow_le (by change 2 ≤ d; omega) 16))
  apply (Nat.mul_le_mul_left c hh).trans
  change c * ((2^(16^2)*4*d) * (orderExponent k+1)^8) ≤
    d * (c * (2^(16^2)*4) * (orderExponent k+1)^8)
  rw [Nat.mul_comm _ d,Nat.mul_assoc d,Nat.mul_left_comm c d,Nat.mul_assoc c]

def externalExponent (k c : ℕ) := max (sizeExponent k * 9) (searchExponent k c) + 1

theorem bound_power (hd : 5 ≤ d) (c : ℕ) :
    (task x).bound c ≤ (Scales.mk d).W^externalExponent k c := by
  have hw : 2 ≤ (Scales.mk d).W := Nat.le_self_pow (show d ≠ 0 by omega) _
  have hu := (setup_bound x).trans (Nat.pow_le_pow_left (size_power x hs hd) 9)
  rw [← pow_mul] at hu
  exact Size.plus hw hu (search_bound x hs hd c)

end GI.Faithful.Window
