module

public import GITheory.Algebra.Finite.DetPolynomial
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

/-!
# Coefficientwise triangularization of the determinant pencil

For a pencil with identity constant term, clear degree j below the
diagonal by subtracting the current strict lower coefficient times
X^j times the whole matrix. This left multiplier is unitriangular,
so the determinant stays fixed. Only coefficients through the desired
degree enter the calculation, including in positive characteristic.
-/

noncomputable section

namespace GI.RAM.Quartic.Affine.Radical

open Polynomial GI.FiniteAlgebra.Radical

variable {R : Type} [CommRing R] {n : ℕ}

abbrev Square (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

def pencil (A : Square n R) : Square n R[X] := 1 + (X : R[X]) • A.map C

def part (A : Square n R[X]) (k : ℕ) : Square n R := A.map (fun x => x.coeff k)

def lower (A : Square n R) : Square n R :=
  Matrix.of fun i j => if j < i then A i j else 0

def sweep (A : Square n R[X]) (k : ℕ) :=
  A - (X : R[X])^k • ((lower (part A k)).map C * A)

def triangle (A : Square n R) : ℕ → Square n R[X]
  | 0 => pencil A
  | k+1 => sweep (triangle A k) (k+1)

theorem part_apply (A : Square n R[X]) (k : ℕ) (i j : Fin n) :
    part A k i j = (A i j).coeff k := rfl

theorem part_pencil (A : Square n R) (k : ℕ) :
    part (pencil A) k = if k = 0 then 1 else if k = 1 then A else 0 := by
  ext i j
  rw [part_apply, pencil, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    coeff_add, mul_comm X (C _), coeff_C_mul, coeff_X, Matrix.one_apply]
  by_cases he : i = j <;> by_cases h : k = 0 <;> by_cases h' : k = 1 <;>
    simp [he, h, h', Matrix.one_apply, coeff_one]
  all_goals exact fun e => (h' e.symm).elim

theorem part_sweep (A : Square n R[X]) (k d : ℕ) :
    part (sweep A k) d =
      if k ≤ d then part A d - lower (part A k) * part A (d-k) else part A d := by
  ext i j
  rw [part_apply, sweep, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    coeff_sub, coeff_X_pow_mul']
  split
  · simp only [Matrix.sub_apply, part_apply, Matrix.mul_apply, finsetSum_coeff,
      Matrix.map_apply, coeff_C_mul]
  · rw [sub_zero, part_apply]

theorem det_sweep (A : Square n R[X]) (k : ℕ) : (sweep A k).det = A.det := by
  let L : Square n R[X] := 1 - (X : R[X])^k • (lower (part A k)).map C
  have e : sweep A k = L * A := by
    unfold L
    rw [sub_mul, one_mul, smul_mul_assoc]
    rfl
  have h : L.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [L, lower, hij.ne, hij.not_gt]
  have hd : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L h]
    simp [L, lower]
  rw [e, Matrix.det_mul, hd, one_mul]

theorem det_triangle (A : Square n R) (k : ℕ) :
    (triangle A k).det = (pencil A).det := by
  induction k with
  | zero => rfl
  | succ k ih => rw [triangle, det_sweep, ih]

theorem constant (A : Square n R) (k : ℕ) : part (triangle A k) 0 = 1 := by
  induction k with
  | zero => rw [triangle, part_pencil, ite_eq_left rfl]
  | succ k ih => rw [triangle, part_sweep, ite_eq_right (Nat.not_succ_le_zero _), ih]

theorem below (A : Square n R) (k d : ℕ) (hd : d ≤ k) (i j : Fin n) (hij : j < i) :
    part (triangle A k) d i j = 0 := by
  induction k with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hd, constant, Matrix.one_apply, ite_eq_right hij.ne']
  | succ k ih =>
    rw [triangle, part_sweep]
    split
    · have := le_antisymm hd ‹_›
      subst d
      rw [Nat.sub_self, constant, mul_one, Matrix.sub_apply]
      simp [lower, hij]
    · exact ih (by omega)

theorem diagonal (A : Square n R) (k : ℕ) :
    (∏ i, triangle A k i i).coeff k = (pencil A).det.coeff k := by
  let q := truncation R (k+1)
  let B := triangle A k
  have h : (q.mapMatrix B).IsUpperTriangular := by
    intro i j hij
    change q (B i j) = 0
    rw [← map_zero q]
    apply agree_iff_mk.mp
    intro d hd
    rw [coeff_zero]
    exact below A k d (by omega) i j hij
  suffices he : Agree (k+1) (∏ i, B i i) B.det by
    rw [← det_triangle A k]
    exact he k (Nat.lt_succ_self _)
  rw [agree_iff_mk, RingHom.map_det, Matrix.det_of_isUpperTriangular h, map_prod]
  rfl

end GI.RAM.Quartic.Affine.Radical
