module

public import GITheory.Algebra.Finite.FixedField

@[expose] public section

/-!
# Frobenius intertwiners in a finite algebra

Multiplying intertwiners adds their twist exponents. The inverse
of an invertible intertwiner realizes the complementary exponent.
This permits the first nontrivial twist to certify a divisor of the
extension degree.
-/

namespace GI.FiniteAlgebra.Nonunit

open Module

variable {K L B : Type*} [Field K] [Field L] [Algebra K L] [Ring B] [Algebra K B]
  (φ : L →ₐ[K] B)

def Twist (i : ℕ) (y : B) := ∀ a : L, y * φ a = φ (a ^ (Nat.card K ^ i)) * y

def Maximal := ∀ y, Twist φ 0 y → y ∈ φ.range

theorem zero_iff (x : B) : Twist φ 0 x ↔ ∀ a, x * φ a = φ a * x := by
  simp [Twist]

theorem scalar (x : L) : Twist φ 0 (φ x) := by
  rw [zero_iff]
  intro a
  rw [← map_mul,← map_mul,mul_comm]

variable {φ} {i j : ℕ} {x y : B}

theorem Twist.mul (h : Twist φ i x) (k : Twist φ j y) : Twist φ (i+j) (x*y) := by
  intro a
  rw [mul_assoc,k,← mul_assoc,h,mul_assoc,← pow_mul,← pow_add,add_comm j i]

theorem Twist.power (h : Twist φ i x) (n : ℕ) : Twist φ (i*n) (x^n) := by
  induction n with
  | zero => simp [Twist]
  | succ n ih =>
    rw [Nat.mul_succ,pow_succ]
    exact ih.mul h

theorem Twist.scaled (h : Twist φ i x) (a : L) : Twist φ i (φ a * x) := by
  simpa only [zero_add] using (scalar φ a).mul h

theorem Twist.sum {ι : Type*} (s : Finset ι) (f : ι → B) (h : ∀ a ∈ s, Twist φ i (f a)) :
    Twist φ i (∑ a ∈ s, f a) := by
  intro v
  rw [Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a ha => h a ha v

variable [Finite K] [Finite L]

theorem full_power (K : Type*) [Field K] [Finite K] [Algebra K L] (a : L) :
    a ^ (Nat.card K ^ finrank K L) = a := by
  let _ := Fintype.ofFinite L
  rw [← Module.natCard_eq_pow_finrank, Nat.card_eq_fintype_card,FiniteField.pow_card]

theorem Twist.central (h : Twist φ (finrank K L) y) : Twist φ 0 y := by
  apply (zero_iff _ _).mpr
  intro a
  rw [h,full_power]

theorem Twist.inverse {u : Bˣ} (h : Twist φ i (u : B)) (e : i + j = finrank K L) :
    Twist φ j (↑u⁻¹ : B) := by
  intro a
  have he := h (a ^ (Nat.card K ^ j))
  rw [← pow_mul,← pow_add,add_comm j i,e,full_power] at he
  rw [← Units.mul_inv_eq_iff_eq_mul,inv_inv,mul_assoc,← he,Units.inv_mul_cancel_left]

theorem different (i : ℕ) (hi : 0 < i) (hu : i < finrank K L) :
    ∃ a : L, a ^ (Nat.card K ^ i) ≠ a := by
  by_contra! h
  let _ := Fintype.ofFinite K
  have he : finrank K L ∣ i := by
    rw [← FiniteField.orderOf_frobeniusAlgHom,orderOf_dvd_iff_pow_eq_one]
    change frobPower K L i = 1
    ext a
    rw [frobPower_apply,AlgHom.one_apply,h]
  exact hu.not_ge (Nat.le_of_dvd hi he)

end GI.FiniteAlgebra.Nonunit
