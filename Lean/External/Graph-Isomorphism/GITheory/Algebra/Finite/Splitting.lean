module

public import GITheory.Algebra.Finite.Fields
public import Mathlib.RingTheory.Idempotents

@[expose] public section

/-!
# The Frobenius kernel splits products of fields

The product isomorphism is used only to prove the properties of the
computed elements. The kernel and the splitting polynomial make sense
on the input algebra without access to its coordinates in the product.
-/

namespace GI.FiniteAlgebra

open Module

variable (p : ℕ) [Fact p.Prime]

theorem prime_fixed {E : Type*} [Field E] [Algebra (ZMod p) E] (x : E) :
    x ^ p = x ↔ ∃ c : ZMod p, algebraMap (ZMod p) E c = x := by
  let := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (mem_bot_iff_intCast p E).mp ((Subfield.mem_bot_iff_pow_eq_self E p).mpr h)
    exact ⟨n, by rw [map_intCast, hn]⟩
  · rintro ⟨c, rfl⟩
    rw [← map_pow, ZMod.pow_card]

/-- The fixed space is obtained from a linear kernel over the prime field. -/
noncomputable def fixedSpace (A : Type*) [CommRing A] [Algebra (ZMod p) A] :
    Submodule (ZMod p) A :=
  LinearMap.ker ((FiniteField.frobeniusAlgHom (ZMod p) A).toLinearMap - LinearMap.id)

/-- A1's splitting polynomial evaluated directly in the input ring. -/
def cut {A : Type*} [CommRing A] [Algebra (ZMod p) A] (x : A) (c : ZMod p) : A :=
  1 - (x - algebraMap (ZMod p) A c) ^ (p - 1)

variable {p} {A : Type*} [CommRing A] [Algebra (ZMod p) A]

theorem mem_fixedSpace (x : A) : x ∈ fixedSpace p A ↔ x ^ p = x := by
  rw [fixedSpace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero, AlgHom.toLinearMap_apply, FiniteField.frobeniusAlgHom_apply, ZMod.card]

variable {ι : Type*} {E : ι → Type*} [∀ i, Field (E i)] [∀ i, Algebra (ZMod p) (E i)]
  (φ : A ≃ₐ[ZMod p] (∀ i, E i))

/-- Combining prime-field coordinates into the product is a linear map. -/
noncomputable def scalarMap : (ι → ZMod p) →ₗ[ZMod p] A :=
  φ.symm.toLinearMap.comp
    (LinearMap.pi (fun i => (Algebra.linearMap (ZMod p) (E i)).comp (LinearMap.proj i)))

theorem scalarMap_apply (a : ι → ZMod p) (i : ι) :
    φ (scalarMap φ a) i = algebraMap (ZMod p) (E i) (a i) := by
  change φ (φ.symm _) i = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

theorem scalarMap_injective : Function.Injective (scalarMap φ) := by
  intro a b h
  funext i
  apply (algebraMap (ZMod p) (E i)).injective
  rw [← scalarMap_apply φ, ← scalarMap_apply φ, h]

theorem scalarMap_range : (scalarMap φ).range = fixedSpace p A := by
  ext x
  rw [LinearMap.mem_range, mem_fixedSpace, ← φ.injective.eq_iff, map_pow]
  constructor
  · rintro ⟨a, rfl⟩
    funext i
    rw [Pi.pow_apply, scalarMap_apply, ← map_pow, ZMod.pow_card]
  · intro h
    have hi (i : ι) := (prime_fixed p (φ x i)).mp (congrFun h i)
    choose a ha using hi
    refine ⟨a, φ.injective (funext fun i => ?_)⟩
    exact (scalarMap_apply φ a i).trans (ha i)

noncomputable def fixedCoords : fixedSpace p A ≃ₗ[ZMod p] (ι → ZMod p) :=
  (LinearEquiv.ofEq _ _ (scalarMap_range φ).symm).trans
    (LinearEquiv.ofInjective (scalarMap φ) (scalarMap_injective φ)).symm

theorem fixedCoords_apply (x : fixedSpace p A) (i : ι) :
    φ x.val i = algebraMap (ZMod p) (E i) (fixedCoords φ x i) := by
  rw [← scalarMap_apply φ]
  have h : scalarMap φ (fixedCoords φ x) = x.val :=
    congrArg (fun y : fixedSpace p A => y.val) ((fixedCoords φ).symm_apply_apply x)
  rw [h]

include φ in
theorem fixedSpace_finrank [Fintype ι] :
    finrank (ZMod p) (fixedSpace p A) = Fintype.card ι :=
  (fixedCoords φ).finrank_eq.trans (Module.finrank_pi _)

/-- Each evaluation separates exactly one scalar value. -/
theorem cut_apply (x : fixedSpace p A) (c : ZMod p) (i : ι) :
    φ (cut p x.val c) i = if fixedCoords φ x i = c then 1 else 0 := by
  simp only [cut, map_sub, map_pow, map_one, AlgEquiv.commutes, Pi.sub_apply,
    Pi.one_apply, Pi.pow_apply, Pi.algebraMap_apply, fixedCoords_apply φ]
  rw [← map_sub, ← map_pow, ZMod.pow_card_sub_one]
  by_cases h : fixedCoords φ x i = c <;> simp [sub_ne_zero, h]

include φ in
theorem cut_complete (x : fixedSpace p A) :
    CompleteOrthogonalIdempotents (cut p x.val) := by
  rw [CompleteOrthogonalIdempotents.iff_ortho_complete]
  constructor
  · intro c d h
    apply φ.injective
    funext i
    rw [map_mul, map_zero, Pi.mul_apply, cut_apply, cut_apply]
    by_cases e : fixedCoords φ x i = c <;> simp [e, h]
  · apply φ.injective
    funext i
    rw [map_sum, map_one, Finset.sum_apply]
    simp [cut_apply]

variable {J : Type*} (b : Basis J (ZMod p) (fixedSpace p A))

/-- Every basis of the fixed space separates any two field factors. -/
theorem basis_separates {i j : ι} (h : i ≠ j) :
    ∃ t, fixedCoords φ (b t) i ≠ fixedCoords φ (b t) j := by
  classical
  by_contra! he
  let π (i : ι) : fixedSpace p A →ₗ[ZMod p] ZMod p :=
    (LinearMap.proj i).comp (fixedCoords φ).toLinearMap
  have hπ : π i = π j := b.ext he
  let x : ι → ZMod p := Pi.single i 1
  have eq : fixedCoords φ ((fixedCoords φ).symm x) i =
      fixedCoords φ ((fixedCoords φ).symm x) j :=
    DFunLike.congr_fun hπ ((fixedCoords φ).symm x)
  simp [x, h.symm] at eq

/-- In the product proof, multiplying the appropriate cuts recovers
exactly one coordinate idempotent. -/
theorem basis_product [Fintype J] [DecidableEq ι] (i : ι) :
    φ (∏ t, cut p (b t).val (fixedCoords φ (b t) i)) = Pi.single i 1 := by
  funext j
  rw [map_prod, Finset.prod_apply]
  by_cases h : j = i
  · subst j
    simp [cut_apply]
  · rw [Pi.single_eq_of_ne h]
    obtain ⟨t, ht⟩ := basis_separates φ b h
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by rw [cut_apply]; simp [ht])

end GI.FiniteAlgebra
