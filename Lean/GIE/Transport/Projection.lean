module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-!
# An integral certificate for simultaneous reduction

Take actual independent columns C over the rationals. The adjugate
identity clears the only denominator. It holds modulo every prime.
-/

namespace GIE.Transport

open Matrix

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

def columns {R : Type*} (A : Matrix m n R) (e : k → n) : Matrix m k R :=
  A.submatrix id e

omit [Fintype m] in
theorem choose_columns (A : Matrix m n ℚ) :
    ∃ (s : Set n) (_ : Fintype s),
      LinearIndependent ℚ (columns A (Subtype.val : s → n)).col ∧
      ∃ B : Matrix s n ℚ, A = columns A Subtype.val * B := by
  classical
  obtain ⟨s,_,_,span,ind⟩ := exists_linearIndepOn_extension (linearIndepOn_empty ℚ A.col)
    (Set.empty_subset (Set.univ : Set n))
  let C := columns A (Subtype.val : s → n)
  have eq : Set.range C.col = A.col '' s := by
    ext u
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨j.val,j.property,rfl⟩
    · rintro ⟨j,h,rfl⟩
      exact ⟨⟨j,h⟩,rfl⟩
  have existsCol (j : n) : ∃ x, C.mulVecLin x = A.col j := by
    change A.col j ∈ LinearMap.range C.mulVecLin
    rw [range_mulVecLin,eq]
    exact span ⟨j,Set.mem_univ _,rfl⟩
  choose X hX using existsCol
  refine ⟨s,inferInstance,ind,Matrix.of (fun i j => X j i),?_⟩
  ext i j
  exact (congrFun (hX j) i).symm

variable [DecidableEq k]

theorem gram_det (C : Matrix m k ℚ) (h : LinearIndependent ℚ C.col) :
    (Cᵀ * C).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (Cᵀ * C).mulVecLin
  rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_transpose_mul_self, LinearMap.ker_eq_bot]
  exact Matrix.mulVec_injective_iff.mpr h

omit [Fintype n] in
theorem project {R : Type*} [CommRing R] (C : Matrix m k R) (B : Matrix k n R) :
    C * (Cᵀ * C).adjugate * (Cᵀ * (C * B)) = (Cᵀ * C).det • (C * B) := by
  rw [← Matrix.mul_assoc Cᵀ, Matrix.mul_assoc, ← Matrix.mul_assoc (Cᵀ * C).adjugate,
    Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]

def liftRat (A : Matrix m n ℤ) : Matrix m n ℚ := A.map (Int.castRingHom ℚ)

theorem lift_gram (C : Matrix m k ℤ) :
    ((Cᵀ * C).det : ℚ) = ((liftRat C)ᵀ * liftRat C).det := by
  change (Int.castRingHom ℚ) _ = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul]
  rfl

omit [Fintype n] in
theorem integral_project (A : Matrix m n ℤ) (C : Matrix m k ℤ)
    (B : Matrix k n ℚ) (h : liftRat A = liftRat C * B) :
    C * (Cᵀ * C).adjugate * (Cᵀ * A) = (Cᵀ * C).det • A := by
  let φ := Int.castRingHom ℚ
  apply Matrix.map_injective (show Function.Injective φ from Int.cast_injective)
  dsimp only
  have ha : (Cᵀ * C).adjugate.map φ = ((liftRat C)ᵀ * liftRat C).adjugate := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply, Matrix.map_mul]
    rfl
  have hs : ((Cᵀ * C).det • A).map φ = ((liftRat C)ᵀ * liftRat C).det • liftRat A := by
    rw [← lift_gram]
    ext i j
    exact map_mul φ _ _
  rw [Matrix.map_mul, Matrix.map_mul, ha, Matrix.map_mul, hs]
  change liftRat C * _ * ((liftRat C)ᵀ * liftRat A) = _
  rw [h, project]

end GIE.Transport
