module

public import GITheory.Algebra.Finite.Cancellation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The two-copy algebra for subspace transport

Let A act on V by a unital algebra homomorphism. A 2-by-2 matrix lies in
the comparison algebra when its entry (i,j) sends the j-th specified
subspace into the i-th. Conjugacy of the two coordinate idempotents is
equivalent to a unit of A mapping the first subspace onto the second.
The representation need not be faithful.
-/

namespace GI.FiniteAlgebra.TwoCopies

open Module Matrix

abbrev Square (A : Type*) := Matrix (Fin 2) (Fin 2) A

variable {F A V : Type*} [Field F] [Ring A] [Algebra F A] [AddCommGroup V] [Module F V]
  (ρ : A →ₐ[F] End F V) (U : Fin 2 → Submodule F V)

def comparison : Subalgebra F (Square A) where
  carrier := {M | ∀ i j, ∀ v ∈ U j, ρ (M i j) v ∈ U i}
  add_mem' {M N} h k i j v hv := by
    rw [Matrix.add_apply, map_add, LinearMap.add_apply]
    exact (U i).add_mem (h i j v hv) (k i j v hv)
  zero_mem' i j v _ := by
    rw [Matrix.zero_apply, map_zero, LinearMap.zero_apply]
    exact (U i).zero_mem
  mul_mem' {M N} h k i j v hv := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, map_add, LinearMap.add_apply,
      map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    exact (U i).add_mem (h i 0 _ (k 0 j v hv)) (h i 1 _ (k 1 j v hv))
  one_mem' i j v hv := by
    rw [Matrix.one_apply]
    split
    · subst j; rw [map_one, one_apply_eq_self]; exact hv
    · rw [map_zero, LinearMap.zero_apply]; exact (U i).zero_mem
  algebraMap_mem' c i j v hv := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply]
    split
    · subst j
      rw [map_smul, map_one, LinearMap.smul_apply, one_apply_eq_self]
      exact (U i).smul_mem c hv
    · rw [smul_zero, map_zero, LinearMap.zero_apply]; exact (U i).zero_mem

theorem mem_iff (M : Square A) :
    M ∈ comparison ρ U ↔ ∀ i j, ∀ v ∈ U j, ρ (M i j) v ∈ U i := Iff.rfl

def coord (i : Fin 2) : comparison ρ U := by
  refine ⟨single i i 1, (mem_iff ρ U _).mpr ?_⟩
  intro j k v hv
  rw [single_apply]
  split
  next h =>
    rw [map_one, one_apply_eq_self, ← h.1, h.2]
    exact hv
  next =>
    rw [map_zero, LinearMap.zero_apply]
    exact (U j).zero_mem

theorem coord_idem (i : Fin 2) : IsIdempotentElem (coord ρ U i) := by
  apply Subtype.ext
  change (single i i (1:A)) * single i i 1 = single i i 1
  rw [single_mul_single_same, one_mul]

theorem complement : coord ρ U 0 + coord ρ U 1 = 1 := by
  apply Subtype.ext
  change (single 0 0 (1:A) : Square A) + single 1 1 1 = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

def extract (M : comparison ρ U) : A := M.val 1 0

theorem extract_valid {M : comparison ρ U} (hm : IsUnit M)
    (he : M * coord ρ U 0 = coord ρ U 1 * M) :
    IsUnit (extract ρ U M) ∧ (U 0).map (ρ (extract ρ U M)) = U 1 := by
  obtain ⟨u,rfl⟩ := hm
  let P := u.val.val
  let Q := u⁻¹.val.val
  have ht : P * single 0 0 1 = single 1 1 1 * P := congrArg Subtype.val he
  have hpq : P * Q = 1 := congrArg Subtype.val u.mul_inv
  have hqp : Q * P = 1 := congrArg Subtype.val u.inv_mul
  have hp₀ := congrArg (fun T : Square A => T 0 0) ht
  have hp₁ := congrArg (fun T : Square A => T 1 1) ht
  simp only [mul_single_apply_same, single_mul_apply_same, mul_one, one_mul,
    single_mul_apply_of_ne _ _ _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    mul_single_apply_of_ne _ _ _ _ _ (by decide : (1 : Fin 2) ≠ 0)] at hp₀ hp₁
  have h₁ := congrArg (fun T : Square A => T 1 1) hpq
  have h₂ := congrArg (fun T : Square A => T 0 0) hqp
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hp₀, ← hp₁, mul_zero, zero_mul,
    add_zero, zero_add, Matrix.one_apply_eq] at h₁ h₂
  change IsUnit (P 1 0) ∧ (U 0).map (ρ (P 1 0)) = U 1
  refine ⟨⟨⟨_,_,h₁,h₂⟩,rfl⟩, le_antisymm ?_ ?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact u.val.property 1 0 v hv
  · intro v hv
    refine ⟨ρ (Q 0 1) v, u⁻¹.val.property 0 1 v hv, ?_⟩
    rw [← mul_apply_eq_comp, ← map_mul, h₁, map_one, one_apply_eq_self]

theorem conjugate_of_unit (u : Aˣ) (h : (U 0).map (ρ u.val) = U 1) :
    Cut.Conjugate (coord ρ U 0) (coord ρ U 1) := by
  let P : Square A := !![0,↑u⁻¹;u.val,0]
  have hp : P ∈ comparison ρ U := by
    intro i j v hv
    fin_cases i <;> fin_cases j
    · change ρ 0 v ∈ U 0
      rw [map_zero, LinearMap.zero_apply]
      exact (U 0).zero_mem
    · change ρ (↑u⁻¹ : A) v ∈ U 0
      change v ∈ U 1 at hv
      rw [← h] at hv
      obtain ⟨w,hw,rfl⟩ := hv
      rw [← mul_apply_eq_comp, ← map_mul, Units.inv_mul, map_one, one_apply_eq_self]
      exact hw
    · change ρ u.val v ∈ U 1
      rw [← h]
      exact Submodule.mem_map.mpr ⟨v,hv,rfl⟩
    · change ρ 0 v ∈ U 1
      rw [map_zero, LinearMap.zero_apply]
      exact (U 1).zero_mem
  let M : comparison ρ U := ⟨P,hp⟩
  have he : M*M = 1 := by
    apply Subtype.ext
    change P*P = 1
    simp [P, Matrix.one_fin_two]
  refine ⟨M,⟨⟨M,M,he,he⟩,rfl⟩,?_⟩
  apply Subtype.ext
  change P * single 0 0 1 = single 1 1 1 * P
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, P]

theorem conjugate_iff :
    Cut.Conjugate (coord ρ U 0) (coord ρ U 1) ↔
      ∃ u : Aˣ, (U 0).map (ρ u.val) = U 1 := by
  constructor
  · rintro ⟨M,hm,he⟩
    obtain ⟨⟨u,hu⟩,ht⟩ := extract_valid ρ U hm he
    exact ⟨u,hu.symm ▸ ht⟩
  · rintro ⟨u,hu⟩
    exact conjugate_of_unit ρ U u hu

end GI.FiniteAlgebra.TwoCopies
