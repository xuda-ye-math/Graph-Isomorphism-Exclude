module

public import GITheory.Group.Affine.LinearOrder
public import GITheory.Group.Affine.Regular
public import Mathlib.Algebra.Module.ZMod

@[expose] public section

/-!
# Linear automorphisms of an elementary abelian translation subgroup

An additive map between prime-field vector spaces is automatically
linear. This identifies the full automorphism group of the regular
abelian subgroup with the corresponding general linear group.
-/

namespace GI.Affine

open scoped IsMulCommutative

variable {M : Type*} [Group M] [IsMulCommutative M] {p ℓ : ℕ}

def automorphisms (M : Type*) [Group M] [IsMulCommutative M] (p : ℕ)
    [Module (ZMod p) (Additive M)] :
    MulAut M ≃* (Additive M ≃ₗ[ZMod p] Additive M) where
  toFun e := { MulEquiv.toAdditive e with
    map_smul' := ZMod.map_smul (MulEquiv.toAdditive e) }
  invFun e := MulEquiv.toAdditive.symm e.toAddEquiv
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem module_order [Finite M] [Fact p.Prime] [Module (ZMod p) (Additive M)]
    (hℓ : ℓ.Prime) (hnd : ¬ ℓ ∣ p) :
    (Nat.card (MulAut M) * Nat.card M).factorization ℓ ≤ 3 * Nat.clog 2 (Nat.card M) := by
  have hc : Nat.card (Additive M) = Nat.card M := Nat.card_congr Additive.toMul
  have hpow : Nat.card M = p ^ Module.finrank (ZMod p) (Additive M) := by
    rw [← hc,Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive M),Nat.card_zmod]
  have hm : ¬ ℓ ∣ Nat.card M := by
    rw [hpow]
    exact fun h => hnd (hℓ.dvd_of_dvd_pow h)
  rw [Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hm,add_zero,Nat.card_congr (automorphisms M p).toEquiv,← hc]
  exact linear_valuation hℓ (by rw [Nat.card_zmod]; exact hnd)

theorem elementary_order [Finite M] (hp : p.Prime) (he : ∀ x : M, x^p = 1)
    (hℓ : ℓ.Prime) (hnd : ¬ ℓ ∣ p) :
    (Nat.card (MulAut M) * Nat.card M).factorization ℓ ≤ 3 * Nat.clog 2 (Nat.card M) := by
  have : Fact p.Prime := ⟨hp⟩
  let hmod : Module (ZMod p) (Additive M) := AddCommGroup.zmodModule (by
    intro x
    apply Additive.toMul.injective
    rw [toMul_nsmul,he]; rfl)
  exact @module_order M _ _ p ℓ _ _ hmod hℓ hnd

end GI.Affine

namespace GI.RightAction.Primitive

variable {G X : Type*} [Group G] [Finite G] {M : Subgroup G} [M.Normal]
    [IsMulCommutative M] {ρ : RightAction G X} (h : ρ.Primitive)
    (hf : Function.Injective ρ.toPerm) (hne : M ≠ ⊥)
include h hf hne

omit [Finite G] in
theorem affine_dvd : Nat.card G ∣ Nat.card (MulAut M) * Nat.card M := by
  let f := Simple.conjugation (MulEquiv.refl M)
  have he : f.ker = M := (Simple.conjugation_kernel _).trans (h.abelian_centralizer hf hne)
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv,he]
  exact Nat.mul_dvd_mul_right f.range.card_subgroup_dvd_card _

theorem affine_valuation : ∃ p : ℕ, p.Prime ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p →
    (Nat.card G).factorization ℓ ≤ 3 * Nat.clog 2 (Nat.card X) := by
  obtain ⟨p,hp,he⟩ := (h.abelian_minimal hf hne).prime_exponent
  refine ⟨p,hp,fun ℓ hℓ hne' => ?_⟩
  rw [← h.abelian_card hf hne]
  exact (Affine.valuation_mono (Nat.mul_pos Nat.card_pos Nat.card_pos) (h.affine_dvd hf hne)).trans
    (Affine.elementary_order hp he hℓ (mt (Nat.prime_dvd_prime_iff_eq hℓ hp).mp hne'))

end GI.RightAction.Primitive
