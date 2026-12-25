module

public import GIE.Transport.Pivots
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

/-! # Squaring, resetting the column bound and comparing fourth moments -/

namespace GIE.Transport

open Matrix
open scoped Kronecker

variable {K m n k r : Type*} [Field K]

def doubled (A : Matrix m n K) : Matrix m (n × n) K :=
  Matrix.of fun i j => A i j.1 * A i j.2

theorem doubled_rows {I : Type*} [DecidableEq I] (A : Family I) (f : n → Finset I) :
    doubled (rows K A f) = rows K A (square f) := by
  ext i ⟨j,t⟩
  exact (rows_square K A f i j t).symm

theorem doubled_mul [Fintype n] (A : Matrix m n K) (D : Matrix n k K) :
    doubled (A * D) = doubled A * (D ⊗ₖ D) := by
  ext i ⟨j,t⟩
  simp only [doubled, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum, Matrix.kronecker_apply]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  exact mul_mul_mul_comm _ _ _ _

variable [Fintype n] [Fintype k]

theorem SameColumns.double {A : Matrix m n K} {C : Matrix m k K} (h : SameColumns A C) :
    SameColumns (doubled A) (doubled C) := by
  obtain ⟨⟨D,hd⟩,⟨E,he⟩⟩ := h
  exact ⟨⟨D ⊗ₖ D,by rw [← doubled_mul, hd]⟩,⟨E ⊗ₖ E,by rw [← doubled_mul,he]⟩⟩

variable [Fintype m] [Fintype r]

def fourth (A : Matrix m n K) := (doubled A)ᵀ * doubled A

omit [Fintype k] [Fintype n] in
theorem fourth_iff {I : Type*} [DecidableEq I] (A B : Family I) (f : n → Finset I) :
    fourth (rows K A f) = fourth (rows K B f) ↔
      moment K A (square (square f)) = moment K B (square (square f)) := by
  unfold fourth
  rw [doubled_rows,doubled_rows,gram_iff]

omit [Fintype k] in
theorem fourth_mul (A : Matrix m n K) (D : Matrix n k K) :
    fourth (A * D) = (D ⊗ₖ D)ᵀ * fourth A * (D ⊗ₖ D) := by
  rw [fourth,doubled_mul,Matrix.transpose_mul,fourth]
  simp only [Matrix.mul_assoc]

theorem compressed_fourth {A : Matrix m n K} {Y : Matrix r n K}
    (h : GramSafe Y) (e : Yᵀ * Y = Aᵀ * A)
    (P : Matrix n k K) (D : Matrix k n K) (eq : A * P * D = A) :
    fourth (A * P) = fourth (Y * P) ↔ fourth A = fourth Y := by
  constructor
  · intro test
    have ey := h.translate e P D eq
    calc
      fourth A = fourth (A * P * D) := congrArg fourth eq.symm
      _ = fourth (Y * P * D) := by rw [fourth_mul _ D,test,← fourth_mul]
      _ = fourth Y := congrArg fourth ey
  · intro test
    rw [fourth_mul, test, ← fourth_mul]

end GIE.Transport
