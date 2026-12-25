module

public import GITheory.Group.Geck.Coordinates
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

/-!
# Matrix weights in the integral root lattice

The Cartan block has weight zero. The weight of each remaining
coordinate is the corresponding root. The weight difference of the
row and column grades the matrix algebra over any field.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}
    {K : Type*} [Field K]

abbrev Rep (b : P.Base) (K : Type*) [Field K] := (Index b → K) ≃ₗ[K] (Index b → K)
abbrev Mat (b : P.Base) (K : Type*) := Matrix (Index b) (Index b) K

def weight (b : P.Base) : Index b → M
  | .inl _ => 0
  | .inr i => P.root i

@[simp] theorem weight_inl (i : b.support) : weight b (.inl i) = 0 := rfl

@[simp] theorem weight_inr (i : ι) : weight b (.inr i) = P.root i := rfl

def Homogeneous (μ : M) (A : Mat b K) : Prop :=
  ∀ i j, A i j ≠ 0 → weight b i - weight b j = μ

def piece (μ : M) (A : Mat b K) : Mat b K :=
  Matrix.of fun i j => if weight b i - weight b j = μ then A i j else 0

theorem piece_apply (μ : M) (A : Mat b K) (i j : Index b) :
    piece μ A i j = if weight b i - weight b j = μ then A i j else 0 := rfl

theorem piece_homogeneous (μ : M) (A : Mat b K) : Homogeneous μ (piece μ A) := by
  intro i j h
  by_contra hn
  exact h (ite_eq_right hn)

variable {μ ν : M} {A B : Mat b K}

theorem Homogeneous.piece_eq (ha : Homogeneous μ A) : piece μ A = A := by
  ext i j
  rw [piece_apply]
  split
  · rfl
  next hn => exact (not_ne_iff.mp (mt (ha i j) hn)).symm

theorem Homogeneous.piece_zero (ha : Homogeneous μ A) (hn : μ ≠ ν) : piece ν A = 0 := by
  ext i j
  rw [piece_apply,Matrix.zero_apply]
  split
  next he =>
    by_contra h
    exact hn ((ha i j h).symm.trans he)
  rfl

theorem piece_add (μ : M) (A B : Mat b K) : piece μ (A+B) = piece μ A + piece μ B := by
  ext i j
  simp only [piece_apply,Matrix.add_apply]
  split <;> simp

theorem piece_smul (μ : M) (c : K) (A : Mat b K) : piece μ (c • A) = c • piece μ A := by
  ext i j
  simp only [piece_apply,Matrix.smul_apply,smul_ite,smul_zero]

theorem Homogeneous.sub (ha : Homogeneous μ A) (hb : Homogeneous μ B) : Homogeneous μ (A-B) := by
  intro i j h
  by_cases h₁ : A i j = 0
  · exact hb i j (by simpa [h₁] using h)
  exact ha i j h₁

theorem Homogeneous.smul (ha : Homogeneous μ A) (c : K) : Homogeneous μ (c • A) := by
  intro i j h
  exact ha i j (fun he => h (by rw [Matrix.smul_apply,he,smul_zero]))

variable [Fintype ι]

theorem Homogeneous.mul (ha : Homogeneous μ A) (hb : Homogeneous ν B) :
    Homogeneous (μ+ν) (A*B) := by
  intro i j h
  rw [Matrix.mul_apply] at h
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hk
  rw [← ha i k h₁,← hb k j h₂]
  abel

theorem Homogeneous.lie (ha : Homogeneous μ A) (hb : Homogeneous ν B) :
    Homogeneous (μ+ν) (A*B - B*A) :=
  (ha.mul hb).sub (add_comm ν μ ▸ hb.mul ha)

def matrix (g : Rep b K) : Mat b K := LinearMap.toMatrix' g.toLinearMap

theorem matrix_apply (g : Rep b K) (i j : Index b) :
    matrix g i j = g (Pi.single j 1) i := LinearMap.toMatrix'_apply _ _ _

theorem matrix_mul (g h : Rep b K) : matrix (g*h) = matrix g * matrix h :=
  LinearMap.toMatrix'_comp g.toLinearMap h.toLinearMap

@[simp] theorem matrix_one : matrix (1 : Rep b K) = 1 := LinearMap.toMatrix'_id

theorem matrix_mulVec (g : Rep b K) (x : Index b → K) : (matrix g).mulVec x = g x :=
  LinearMap.toMatrix'_mulVec _ _

theorem matrix_injective : Function.Injective (matrix (b := b) (K := K)) := by
  intro g h he
  apply LinearEquiv.ext
  intro x
  rw [← matrix_mulVec g,he,matrix_mulVec]

end GI.Geck.Bruhat
