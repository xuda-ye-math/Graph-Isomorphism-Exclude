module

public import GITheory.Group.Height.Outer.Geck.Weights.Basic
public import Mathlib.LinearAlgebra.RootSystem.WeylGroup

@[expose] public section

/-!
# Weyl action on matrix degrees

A matrix moving weight spaces by a Weyl element takes homogeneous
operators to operators of the corresponding reflected degree.
The inverse statement follows by intertwining block projections.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}
    {K : Type*} [Field K]

variable [Fintype ι]

def Moves (w : P.weylGroup) (g : Rep b K) : Prop :=
  ∀ i j, matrix g i j ≠ 0 → weight b i = w • weight b j

variable {w v : P.weylGroup} {g h : Rep b K}

theorem Moves.one : Moves (1 : P.weylGroup) (1 : Rep b K) := by
  intro i j he
  by_cases h : i = j
  · simp [h]
  exact (he (by simp [h])).elim

theorem Moves.mul (hg : Moves w g) (hh : Moves v h) : Moves (w*v) (g*h) := by
  intro i j he
  rw [matrix_mul,Matrix.mul_apply] at he
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  obtain ⟨hu,ht⟩ := mul_ne_zero_iff.mp hk
  rw [hg i k hu,hh k j ht,mul_smul]

private def proj (b : P.Base) (K : Type*) [Field K] (μ : M) : Mat b K :=
  Matrix.diagonal fun i => if weight b i = μ then 1 else 0

private theorem moves_iff :
    Moves w g ↔ ∀ μ, proj b K (w • μ) * matrix g = matrix g * proj b K μ := by
  constructor
  · intro hg μ
    ext i j
    simp only [proj,Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases h : matrix g i j = 0
    · simp [h]
    simp [hg i j h]
  intro h i j he
  have hf := congrArg (fun A : Mat b K => A i j) (h (weight b j))
  by_contra hn
  simp [proj,Matrix.diagonal_mul,Matrix.mul_diagonal,hn] at hf
  exact he hf.symm

theorem Moves.inv (hg : Moves w g) : Moves w⁻¹ g⁻¹ := by
  apply moves_iff.mpr
  intro μ
  have he := moves_iff.mp hg (w⁻¹ • μ)
  rw [smul_inv_smul] at he
  have hi : matrix g * matrix g⁻¹ = 1 := by rw [← matrix_mul,mul_inv_cancel,matrix_one]
  have hj : matrix g⁻¹ * matrix g = 1 := by rw [← matrix_mul,inv_mul_cancel,matrix_one]
  calc
    _ = matrix g⁻¹ * (matrix g * proj b K (w⁻¹ • μ)) * matrix g⁻¹ := by
      rw [← Matrix.mul_assoc,hj,one_mul]
    _ = _ := by rw [← he,Matrix.mul_assoc,Matrix.mul_assoc,hi,mul_one]

theorem Moves.conj {A : Mat b K} {μ : M} (hg : Moves w g) (ha : Homogeneous μ A) :
    Homogeneous (w • μ) (matrix g * A * matrix g⁻¹) := by
  intro i j he
  rw [Matrix.mul_apply] at he
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hk
  rw [Matrix.mul_apply] at h₁
  obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₁
  obtain ⟨h₃,h₄⟩ := mul_ne_zero_iff.mp hl
  rw [← ha l k h₄,smul_sub,hg i l h₃,hg.inv k j h₂,smul_inv_smul]

end GI.Geck.Bruhat
