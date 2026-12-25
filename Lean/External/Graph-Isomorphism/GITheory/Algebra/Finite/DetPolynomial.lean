module

public import Mathlib.RingTheory.MatrixPolynomialAlgebra
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

/-!
# Determinants of formal products in a matrix representation

A word `P` has coefficients in a possibly noncommutative ring. Applying a
matrix representation coefficientwise and taking the determinant is
multiplicative and respects congruence through any fixed degree. Replacing
`X` by `X^k` in a linear factor replaces it in the determinant as well.
-/

noncomputable section

namespace GI.FiniteAlgebra.Radical

open Polynomial Matrix

variable {A K ι : Type*} [Ring A] [CommRing K] [Fintype ι] [DecidableEq ι]

def Agree (n : ℕ) (P Q : A[X]) : Prop := ∀ i < n, P.coeff i = Q.coeff i

theorem Agree.refl (n : ℕ) (P : A[X]) : Agree n P P := fun _ _ => rfl

theorem Agree.symm {n : ℕ} {P Q : A[X]} (h : Agree n P Q) : Agree n Q P :=
  fun i hi => (h i hi).symm

theorem Agree.trans {n : ℕ} {P Q T : A[X]} (h : Agree n P Q) (h' : Agree n Q T) :
    Agree n P T := fun i hi => (h i hi).trans (h' i hi)

theorem agree_iff_dvd {n : ℕ} {P Q : A[X]} :
    Agree n P Q ↔ X ^ n ∣ P - Q := by
  simp only [Agree, X_pow_dvd_iff, coeff_sub, sub_eq_zero]

def truncation (K : Type*) [CommRing K] (n : ℕ) :=
  Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ n})

theorem agree_iff_mk {n : ℕ} {P Q : K[X]} :
    Agree n P Q ↔ truncation K n P = truncation K n Q := by
  rw [truncation, Ideal.Quotient.eq, Ideal.mem_span_singleton, agree_iff_dvd]

theorem Agree.mul {n : ℕ} {P Q R S : K[X]} (h : Agree n P Q) (h' : Agree n R S) :
    Agree n (P*R) (Q*S) := by
  rw [agree_iff_mk, map_mul, map_mul, agree_iff_mk.mp h, agree_iff_mk.mp h']

def atom (k : ℕ) (x : A) : A[X] := 1 + C x * X ^ k

variable (ρ : A →+* Matrix ι ι K)

def wordMatrix (P : A[X]) : Matrix ι ι K[X] := matPolyEquiv.symm (P.map ρ)

def detWord (P : A[X]) : K[X] := (wordMatrix ρ P).det

def D (x : A) : K[X] := (1 + (X : K[X]) • (ρ x).map C).det

theorem detWord_mul (P Q : A[X]) : detWord ρ (P*Q) = detWord ρ P * detWord ρ Q := by
  rw [detWord, wordMatrix, Polynomial.map_mul, map_mul, det_mul]
  rfl

theorem detWord_one : detWord ρ 1 = 1 := by
  rw [detWord, wordMatrix, Polynomial.map_one, map_one, det_one]

theorem detWord_agree {P Q : A[X]} {n : ℕ} (h : Agree n P Q) :
    Agree n (detWord ρ P) (detWord ρ Q) := by
  rw [agree_iff_mk, detWord, detWord, RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply,
    ← agree_iff_mk]
  intro a ha
  rw [wordMatrix, wordMatrix, matPolyEquiv_symm_apply_coeff, matPolyEquiv_symm_apply_coeff,
    coeff_map, coeff_map, h _ ha]

theorem wordMatrix_atom (x : A) (k : ℕ) :
    wordMatrix ρ (atom k x) = 1 + (X : K[X]) ^ k • (ρ x).map C := by
  have hx : (diagonal fun _ : ι => (X : K[X])) = (X : K[X]) • (1 : Matrix ι ι K[X]) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [wordMatrix, atom, Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_add, map_one, map_mul,
    matPolyEquiv_symm_C, map_pow, matPolyEquiv_symm_X, hx, smul_pow, one_pow, Matrix.mul_smul,
    mul_one]

theorem detWord_atom (x : A) (k : ℕ) : detWord ρ (atom k x) = expand K k (D ρ x) := by
  rw [detWord, wordMatrix_atom, D, AlgHom.map_det]
  congr 1
  rw [map_add, map_one]
  congr 1
  apply Matrix.ext
  intro i j
  change X ^ k * C (ρ x i j) = expand K k (X * C (ρ x i j))
  rw [map_mul, expand_X, expand_C]

theorem detWord_linear (x : A) : detWord ρ (atom 1 x) = D ρ x := by
  rw [detWord_atom, expand_one]

theorem D_degree (x : A) : (D ρ x).natDegree ≤ Fintype.card ι := by
  have h := natDegree_det_X_add_C_le (ρ x) 1
  rw [Matrix.map_one _ (map_zero _) (map_one _), add_comm] at h
  exact h

theorem D_const (x : A) : (D ρ x).coeff 0 = 1 := by
  have h := coeff_det_X_add_C_zero (ρ x) 1
  rw [Matrix.map_one _ (map_zero _) (map_one _), add_comm, det_one] at h
  exact h

theorem D_zero : D ρ 0 = 1 := by
  rw [D, map_zero, Matrix.map_zero _ (map_zero _), smul_zero, add_zero, det_one]

theorem higher_atom {j k : ℕ} (hj : 0 < j) (hk : 2 ≤ k) {z : A}
    (h : Agree j (D ρ z) 1) : Agree (j+1) (detWord ρ (atom k z)) 1 := by
  rw [detWord_atom]
  intro i hi
  have hlt : i / k < j := (Nat.div_lt_iff_lt_mul (by omega)).mpr <|
    lt_of_lt_of_le (by omega : i < j * 2) (Nat.mul_le_mul_left _ hk)
  calc
    (expand K k (D ρ z)).coeff i = (expand K k (1 : K[X])).coeff i := by
      rw [coeff_expand (by omega), coeff_expand (by omega), h _ hlt]
    _ = _ := by rw [map_one]

end GI.FiniteAlgebra.Radical
