module

public import GITheory.Algebra.Finite.Fields

@[expose] public section

/-!
# Subfields cut out by a Frobenius equation

Over a finite base of order `q`, the equation `x^(q^n) = x` is linear
over that base. When `n` divides the ambient extension degree its kernel
is a field of degree exactly `n`.
-/

noncomputable section

namespace GI.FiniteAlgebra

open Module Polynomial

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Finite K]

def frobPower (n : ℕ) : L →ₐ[K] L :=
  let _ := Fintype.ofFinite K
  FiniteField.frobeniusAlgHom K L ^ n

theorem frobPower_apply (n : ℕ) (x : L) : frobPower K L n x = x ^ (Nat.card K ^ n) := by
  let := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]
  change (FiniteField.frobeniusAlgHom K L ^ n) x = _
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, AlgHom.mul_apply, ih, FiniteField.frobeniusAlgHom_apply,
      ← pow_mul, pow_succ' (Fintype.card K)]

def fixedField (n : ℕ) : IntermediateField K L where
  carrier := {x | frobPower K L n x = x}
  add_mem' {x y} hx hy := (map_add _ x y).trans (congrArg₂ (· + ·) hx hy)
  mul_mem' {x y} hx hy := (map_mul _ x y).trans (congrArg₂ (· * ·) hx hy)
  algebraMap_mem' := (frobPower K L n).commutes
  inv_mem' x hx := (map_inv₀ _ x).trans (congrArg Inv.inv hx)

theorem mem_fixedField (n : ℕ) (x : L) :
    x ∈ fixedField K L n ↔ x ^ (Nat.card K ^ n) = x := by
  change frobPower K L n x = x ↔ _
  rw [frobPower_apply]

theorem fixedField_kernel (n : ℕ) : (fixedField K L n).toSubalgebra.toSubmodule =
    LinearMap.ker ((frobPower K L n).toLinearMap - LinearMap.id) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  rfl

variable [Finite L]

theorem fixedField_degree_dvd (n : ℕ) : finrank K (fixedField K L n) ∣ n := by
  let := Fintype.ofFinite K
  let S := fixedField K L n
  rw [← FiniteField.orderOf_frobeniusAlgHom, orderOf_dvd_iff_pow_eq_one]
  change frobPower K S n = 1
  apply AlgHom.ext
  intro x
  rw [frobPower_apply, AlgHom.one_apply]
  apply Subtype.ext
  rw [IntermediateField.coe_pow]
  exact (mem_fixedField K L n x.val).mp x.property

theorem fixedField_finrank {n : ℕ} (hn : n ≠ 0) (h : n ∣ finrank K L) :
    finrank K (fixedField K L n) = n := by
  refine le_antisymm (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (fixedField_degree_dvd K L n)) ?_
  obtain ⟨p, hp⟩ := CharP.exists K
  let : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  let : NeZero n := ⟨hn⟩
  let D := FiniteField.Extension K p n
  have hd : finrank K D = n := FiniteField.finrank_extension K p n
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (show finrank K D ∣ finrank K L from hd.symm ▸ h)
  have hr (x : D) : f x ∈ (fixedField K L n).toSubalgebra := by
    let := Fintype.ofFinite D
    have he : Nat.card K ^ n = Fintype.card D := by
      rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := K) (V := D), hd]
    exact (mem_fixedField K L n _).mpr (by rw [he, ← map_pow, FiniteField.pow_card])
  let i := f.codRestrict (fixedField K L n).toSubalgebra hr
  exact hd.ge.trans (LinearMap.finrank_le_finrank_of_injective
    (f := i.toLinearMap) i.injective)

/-- The degree of an element is its least positive Frobenius period. -/
theorem minpoly_degree_dvd_iff (x : L) (n : ℕ) :
    (minpoly K x).natDegree ∣ n ↔ frobPower K L n x = x := by
  have hi := Algebra.IsIntegral.isIntegral (R := K) x
  rw [(minpoly.irreducible hi).natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X,
    frobPower_apply]
  have h₀ : aeval x ((X : K[X]) ^ Nat.card K ^ n - X) = 0 ↔ x ^ Nat.card K ^ n = x := by
    rw [map_sub, map_pow, aeval_X, sub_eq_zero]
  rw [← h₀]
  exact ⟨fun h => by
    obtain ⟨g, hg⟩ := h
    rw [hg, map_mul, minpoly.aeval, zero_mul], minpoly.dvd K x⟩

theorem minpoly_degree_dvd (x : L) : (minpoly K x).natDegree ∣ finrank K L := by
  let := Fintype.ofFinite L
  rw [minpoly_degree_dvd_iff, frobPower_apply, ← Module.natCard_eq_pow_finrank,
    Nat.card_eq_fintype_card, FiniteField.pow_card]

end GI.FiniteAlgebra
