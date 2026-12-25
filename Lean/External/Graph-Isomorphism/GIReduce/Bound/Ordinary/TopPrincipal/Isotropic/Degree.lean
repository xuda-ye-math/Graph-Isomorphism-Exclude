module

public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Characters
public import Mathlib.FieldTheory.Finiteness

@[expose] public section

/-!
# A splitting field of degree divisible by the chief prime

A nontrivial commutator scalar has order the chief prime. The
geometric sum for an extension of that degree is divisible by
the same prime. Thus the order of the extended multiplicative
group kills each projective representative already over the base.
-/

noncomputable section

namespace GI.Vector.Coordinates.Isotropic

open Module GI.FiniteAlgebra

theorem geometric {q r : ℕ} (hq : 1 ≤ q) (hr : r ∣ q-1) : r * (q-1) ∣ q^r-1 := by
  rw [← geom_sum_mul_of_one_le hq]
  apply Nat.mul_dvd_mul_right
  have h : (q : ZMod r) = 1 := by
    have he := (ZMod.natCast_eq_zero_iff _ _).mpr hr
    rw [Nat.cast_sub hq, Nat.cast_one, sub_eq_zero] at he
    exact he
  rw [← ZMod.natCast_eq_zero_iff]
  simp [h]

namespace Chief

variable {E V M : Type} [Field E] [Finite E] [AddCommGroup V] [Module E V]
    [Group M] [Nontrivial M] {τ : ProjectiveRight E M V} {r : ℕ} [Fact r.Prime]
    (H : Chief τ r)

include H

theorem divides : r ∣ Nat.card E - 1 := by
  let _ := Fintype.ofFinite E
  have : Nontrivial V := H.nontrivial
  obtain ⟨x,hx⟩ := exists_ne (1 : M)
  obtain ⟨y,hy⟩ : ∃ y, H.phase x y ≠ 1 := by
    by_contra! h
    apply hx
    apply H.injective
    apply LinearMap.ext_on_range H.full
    intro y
    rw [H.conjugation, h, one_smul, τ.conjugation.act_one]
  have hpow := (H.relation x y).root (lift_ne τ y) (H.scalar_pow x)
  have hne : H.phase x y ≠ 0 := by
    intro h
    rw [h, zero_pow (Fact.out : r.Prime).ne_zero] at hpow
    exact zero_ne_one hpow
  rw [← orderOf_eq_prime hpow hy, Nat.card_eq_fintype_card]
  exact orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one _ hne)

theorem split (F : Type) [Field F] [Finite F] [Algebra E F]
    (hd : r ∣ finrank E F) (x : M) : lift τ x ^ (Nat.card F - 1) = 1 := by
  have : Nontrivial V := H.nontrivial
  obtain ⟨c,hc⟩ := H.scalar_pow x
  have h : r * (Nat.card E - 1) ∣ Nat.card F - 1 := by
    rw [Module.natCard_eq_pow_finrank (K := E) (V := F)]
    exact (geometric Finite.one_lt_card.le H.divides).trans (Nat.pow_sub_one_dvd_pow_sub_one _ hd)
  obtain ⟨k,hk⟩ := h
  have he : (c : E) ^ (Nat.card E - 1) = 1 := by
    let _ := Fintype.ofFinite E
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one _ c.ne_zero
  rw [hk, pow_mul, pow_mul, hc, smul_pow, he, one_smul, one_pow, one_pow]

end Chief
end GI.Vector.Coordinates.Isotropic
