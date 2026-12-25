module

public import GITheory.Group.Affine.Geometric
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

@[expose] public section

/-!
# Nondefining prime valuations of the order of a linear group

For any finite field the valuation of the order of the full linear
group at a prime not dividing the field size is at most three times
the binary logarithm of the vector space size, rounded up.
-/

namespace GI.Affine

variable {q ℓ : ℕ}

theorem difference_valuation (hq : 1 < q) (hℓ : ℓ.Prime) (hnd : ¬ ℓ ∣ q)
    {m i : ℕ} (hi : i < m) :
    (q^m - q^i).factorization ℓ = (q^(m-i) - 1).factorization ℓ := by
  have he : q^m - q^i = q^i * (q^(m-i) - 1) := by
    rw [Nat.mul_sub,mul_one,← pow_add,Nat.add_sub_of_le hi.le]
  rw [he,Nat.factorization_mul (pow_ne_zero _ (by omega))
    (positive_difference hq (by omega)).ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun h => hnd (hℓ.dvd_of_dvd_pow h)),zero_add]

theorem matrix_valuation (hq : 1 < q) (hℓ : ℓ.Prime) (hnd : ¬ ℓ ∣ q) (m : ℕ) :
    (∏ i : Fin m, (q^m - q^i.val)).factorization ℓ ≤ 3 * Nat.clog 2 (q^m) := by
  have hpos (i : Fin m) (_ : i ∈ Finset.univ) : q^m - q^i.val ≠ 0 :=
    (Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hq i.isLt)).ne'
  rw [Nat.factorization_prod hpos,Finset.sum_apply']
  apply le_trans _ (sum_valuation hq hℓ hnd m)
  rw [← Fin.sum_univ_eq_sum_range (fun j => (q^(j+1) - 1).factorization ℓ),
    ← Equiv.sum_comp Fin.revPerm (fun i : Fin m => (q^(i.val+1) - 1).factorization ℓ)]
  apply Finset.sum_le_sum
  intro i _
  rw [difference_valuation hq hℓ hnd i.isLt]
  change _ ≤ (q^(i.rev.val+1) - 1).factorization ℓ
  rw [Fin.val_rev,show m - (i.val + 1) + 1 = m - i.val by omega]

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V]

theorem linear_order :
    Nat.card (V ≃ₗ[F] V) =
      ∏ i : Fin (Module.finrank F V),
        ((Nat.card F)^(Module.finrank F V) - (Nat.card F)^i.val) := by
  let _ := Fintype.ofFinite F
  let e := (Matrix.GeneralLinearGroup.toLin' (Module.finBasis F V)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv F V)
  rw [← Nat.card_congr e.toEquiv,Matrix.card_GL_field,Nat.card_eq_fintype_card (α := F)]

theorem linear_valuation (hℓ : ℓ.Prime) (hnd : ¬ ℓ ∣ Nat.card F) :
    (Nat.card (V ≃ₗ[F] V)).factorization ℓ ≤ 3 * Nat.clog 2 (Nat.card V) := by
  rw [linear_order,Module.natCard_eq_pow_finrank (K := F) (V := V)]
  exact matrix_valuation Finite.one_lt_card hℓ hnd _

end GI.Affine
