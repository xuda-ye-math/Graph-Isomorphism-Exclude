module

public import GITheory.Algebra.Finite.Fields

@[expose] public section

/-!
# A trace test that detects proper finite field quotients

The sum of the first `k` Frobenius powers agrees with the absolute trace on
a field of degree `k` over the prime field. On a ring with a
proper quotient onto this field, that formula must disagree with the scalar
trace from the quotient on at least one input basis element. This works
also for nonreduced input rings, so the factor search handles inseparability
and repeated factors without calling an inverse Frobenius.
-/

noncomputable section

namespace GI.FiniteAlgebra

open Module

variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [Algebra (ZMod p) A]

def traceSum : ℕ → A →ₗ[ZMod p] A
  | 0 => 0
  | k + 1 => LinearMap.id +
      (FiniteField.frobeniusAlgHom (ZMod p) A).toLinearMap.comp (traceSum k)

variable {A}

theorem traceSum_zero (x : A) : traceSum p A 0 x = 0 := rfl

theorem traceSum_succ (k : ℕ) (x : A) :
    traceSum p A (k+1) x = x + (traceSum p A k x) ^ p := by
  rw [traceSum, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, FiniteField.frobeniusAlgHom_apply, ZMod.card]

theorem traceSum_eq (k : ℕ) (x : A) :
    traceSum p A k x = ∑ j ∈ Finset.range k, x ^ (p ^ j) := by
  induction k with
  | zero => simp [traceSum_zero]
  | succ k ih =>
    rw [traceSum, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply, ih,
      map_sum, Finset.sum_range_succ', add_comm]
    simp only [AlgHom.toLinearMap_apply, FiniteField.frobeniusAlgHom_apply, ZMod.card,
      ← pow_mul, ← pow_succ, pow_zero, pow_one]

theorem traceSum_shift (k : ℕ) (x : A) :
    x + (traceSum p A k x) ^ p = traceSum p A k x + x ^ (p ^ k) := by
  rw [← traceSum_succ, traceSum_eq, Finset.sum_range_succ, traceSum_eq]

theorem traceSum_mul_idempotent (k : ℕ) {e : A} (he : IsIdempotentElem e) (x : A) :
    traceSum p A k (e*x) = e * traceSum p A k x := by
  rw [traceSum_eq, traceSum_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [mul_pow, he.pow_eq (pow_ne_zero j (Fact.out : p.Prime).ne_zero)]

variable {p}

theorem traceSum_field {D : Type*} [Field D] [Finite D] [Algebra (ZMod p) D] (x : D) :
    traceSum p D (finrank (ZMod p) D) x = algebraMap (ZMod p) D (Algebra.trace (ZMod p) D x) := by
  rw [traceSum_eq, FiniteField.algebraMap_trace_eq_sum_pow, Nat.card_zmod]

theorem traceSum_detects_quotient {D : Type*} [Field D] [Finite D] [Algebra (ZMod p) D]
    (π : A →ₐ[ZMod p] D) (hs : Function.Surjective π) {z : A} (hz : z ≠ 0) (hk : π z = 0)
    {ι : Type*} (b : Basis ι (ZMod p) A) :
    ∃ i, traceSum p A (finrank (ZMod p) D) (b i) ≠
      algebraMap (ZMod p) A (Algebra.trace (ZMod p) D (π (b i))) := by
  let k := finrank (ZMod p) D
  have hp := (Fact.out : p.Prime)
  have hkpos : 0 < k := finrank_pos
  by_contra! hb
  have heq : traceSum p A k = (Algebra.linearMap (ZMod p) A).comp
      ((Algebra.trace (ZMod p) D).comp π.toLinearMap) := b.ext hb
  have eq (x : A) : traceSum p A k x = algebraMap (ZMod p) A
      (Algebra.trace (ZMod p) D (π x)) := LinearMap.congr_fun heq x
  have hz' : z ^ (p ^ k) = z := by
    have h := traceSum_shift p k z
    rw [eq, hk, map_zero, map_zero, zero_pow hp.ne_zero, add_zero, zero_add] at h
    exact h.symm
  let e := z ^ (p ^ k - 1)
  have hn : 1 < p ^ k := one_lt_pow₀ hp.one_lt hkpos.ne'
  have he : e * z = z := by
    rw [show e = z ^ (p ^ k - 1) from rfl, ← pow_succ, Nat.sub_add_cancel hn.le, hz']
  have hei : IsIdempotentElem e := by
    have h (n : ℕ) : e * z ^ (n+1) = z ^ (n+1) := by rw [pow_succ', ← mul_assoc, he]
    have hh := h (p ^ k - 2)
    rw [show p ^ k - 2 + 1 = p ^ k - 1 by omega] at hh
    exact hh
  have hez : π e = 0 := by
    dsimp [e]
    rw [map_pow, hk, zero_pow (by omega)]
  obtain ⟨y, hy⟩ := Algebra.trace_surjective (ZMod p) D 1
  obtain ⟨x, rfl⟩ := hs y
  have h := traceSum_mul_idempotent p k hei x
  rw [eq, eq, map_mul, hez, zero_mul, map_zero, map_zero, hy, map_one, mul_one] at h
  exact hz (by rw [← he, ← h, zero_mul])

end GI.FiniteAlgebra
