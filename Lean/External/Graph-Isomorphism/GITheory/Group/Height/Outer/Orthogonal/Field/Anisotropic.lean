module

public import GITheory.Group.Height.Outer.Orthogonal.Basic
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-!
# Anisotropic similarities with split finite order

An operator fixed by the field-cardinality power is killed by a product
of distinct linear factors. On an anisotropic space the multiplier
determines the square of every eigenvalue. Removing the factors therefore
identifies the square of the operator, including in characteristic two.
-/

namespace GI.Height.OuterBudget.Quad

open Polynomial

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]

private theorem annihilate (g : Module.End F Z) (s : Finset F) (P : F[X])
    (h : ∀ a ∈ s, ∀ v : Z, g v = a • v → v ≠ 0 → P.eval a = 0)
    (x : Z) (hx : (aeval g (∏ a ∈ s, (X - C a : F[X]))) x = 0) :
    (aeval g P) x = 0 := by
  classical
  induction s using Finset.induction_on generalizing P x with
  | empty =>
    simp at hx
    rw [hx, map_zero]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hx
    by_cases hp : P.eval a = 0
    · obtain ⟨R, hR⟩ := (dvd_iff_isRoot.mpr hp : X - C a ∣ P)
      have hh : ∀ b ∈ s, ∀ v : Z, g v = b • v → v ≠ 0 → R.eval b = 0 := by
        intro b hb v hv hn
        have hw := h b (Finset.mem_insert_of_mem hb) v hv hn
        rw [hR, eval_mul, eval_sub, eval_X, eval_C] at hw
        exact (mul_eq_zero.mp hw).resolve_left (sub_ne_zero.mpr (ne_of_mem_of_not_mem hb ha))
      rw [hR, mul_comm, map_mul, mul_apply_eq_comp]
      rw [mul_comm, map_mul, mul_apply_eq_comp] at hx
      exact ih R hh _ hx
    · rw [map_mul, mul_apply_eq_comp, map_sub, aeval_X, aeval_C, LinearMap.sub_apply,
        Module.algebraMap_end_apply] at hx
      apply ih P (fun b hb => h b (Finset.mem_insert_of_mem hb)) x
      by_contra hw
      exact hp (h a (Finset.mem_insert_self _ _) _ (sub_eq_zero.mp hx) hw)

private theorem field_factors (F : Type*) [Field F] [Fintype F] :
    (X ^ Fintype.card F - X : F[X]) = ∏ a : F, (X - C a) := by
  have hs : Splits (X ^ Fintype.card F - X : F[X]) := by
    apply splits_iff_card_roots.mpr
    rw [FiniteField.roots_X_pow_card_sub_X,
      Polynomial.natDegree_X_pow_sub_X Fintype.one_lt_card]
    rfl
  have hm : Monic (X ^ Fintype.card F - X : F[X]) := by
    apply monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast (Fintype.one_lt_card (α := F))
  rw [hs.eq_prod_roots_of_monic hm, FiniteField.roots_X_pow_card_sub_X]
  rfl

theorem anisotropic_square [Finite F] {R : QuadraticForm F Z}
    (han : ∀ x, R x = 0 → x = 0) (g : Z ≃ₗ[F] Z) (t : F)
    (hm : ∀ x, R (g x) = t ^ 2 * R x) (hp : ∀ x, (g ^ Nat.card F) x = g x) :
    ∀ x, g (g x) = t ^ 2 • x := by
  let := Fintype.ofFinite F
  have hpow (n : ℕ) : (g.toLinearMap : Module.End F Z) ^ n = (g ^ n).toLinearMap := by
    induction n with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ n ih => rw [pow_succ, pow_succ, ih]; rfl
  have he : ∀ a ∈ (Finset.univ : Finset F), ∀ v : Z, g.toLinearMap v = a • v →
      v ≠ 0 → (X ^ 2 - C (t ^ 2) : F[X]).eval a = 0 := by
    intro a _ v hv hn
    change g v = a • v at hv
    have hw := hm v
    rw [hv, R.map_smul, smul_eq_mul, ← pow_two] at hw
    rw [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
    exact mul_right_cancel₀ (fun e => hn (han _ e)) hw
  intro x
  have hx : (aeval g.toLinearMap (∏ a : F, (X - C a : F[X]))) x = 0 := by
    rw [← field_factors, map_sub, map_pow, aeval_X, LinearMap.sub_apply, hpow,
      ← Nat.card_eq_fintype_card]
    exact sub_eq_zero.mpr (hp x)
  have h := annihilate g.toLinearMap Finset.univ _ he x hx
  rw [map_sub, map_pow, aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply,
    pow_two, mul_apply_eq_comp] at h
  exact sub_eq_zero.mp h

end GI.Height.OuterBudget.Quad
