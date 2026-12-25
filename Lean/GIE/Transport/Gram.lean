module

public import GIE.Transport.Projection
public import GIE.Transport.PrimeBound
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-! # Small integer witnesses for equality of row spans -/

namespace GIE.Transport

open Matrix

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

/-- Every row of A is a linear combination of rows of its Gram matrix.
The converse inclusion holds over any field. -/
def GramSafe {K : Type*} [Field K] (A : Matrix m n K) : Prop :=
  ∃ W : Matrix m n K, W * (Aᵀ * A) = A

def BinaryEntries (A : Matrix m n ℤ) : Prop :=
  ∀ i j, A i j = 0 ∨ A i j = 1

omit [Fintype n] in
theorem gram_bound [DecidableEq k] (C : Matrix m k ℤ) (hc : BinaryEntries C)
    (hk : Fintype.card k ≤ Fintype.card m) :
    (Cᵀ * C).det.natAbs ≤ 2^(2*(Fintype.card m)^2) := by
  have h (i j : k) : AbsoluteValue.abs ((Cᵀ * C) i j) ≤ (Fintype.card m : ℤ) := by
    rw [Matrix.mul_apply]
    change |∑ x : m, C x i * C x j| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _x : m, (1 : ℤ) := by
        apply Finset.sum_le_sum
        intro x _
        rcases hc x i with hi|hi <;> rcases hc x j with hj|hj <;> simp [hi,hj]
      _ = _ := by simp
  have hb := Matrix.det_le h
  change |(Cᵀ*C).det| ≤ _ at hb
  rw [nsmul_eq_mul, ← Int.natCast_natAbs] at hb
  refine le_trans ?_ (det_bits _ _ hk)
  exact_mod_cast hb

omit [Fintype m] [Fintype k] in
theorem pick_rows [DecidableEq n] {R : Type*} [CommRing R] (B : Matrix n m R) (e : k → n) :
    (1 : Matrix n n R).submatrix e id * B = B.submatrix e id := by
  simpa only [Matrix.one_mul, Matrix.submatrix_id_id] using
    (Matrix.submatrix_mul (1 : Matrix n n R) B e id id Function.bijective_id).symm

theorem integer_certificate (A : Matrix m n ℤ) (ha : BinaryEntries A) :
    ∃ (D : ℤ) (P : Matrix m n ℤ), D ≠ 0 ∧ D.natAbs ≤ 2^(2*(Fintype.card m)^2) ∧
      P * (Aᵀ * A) = D • A := by
  classical
  obtain ⟨s,fs,hs,B,eq⟩ := choose_columns (liftRat A)
  let e : s → n := Subtype.val
  let C := columns A e
  have ind : LinearIndependent ℚ (liftRat C).col := hs
  have hk : Fintype.card s ≤ Fintype.card m := by
    simpa using ind.fintype_card_le_finrank
  let U := (1 : Matrix n n ℤ).submatrix e id
  refine ⟨(Cᵀ*C).det,C * (Cᵀ*C).adjugate * U,?_,gram_bound C (fun i j => ha i (e j)) hk,?_⟩
  · intro hz
    apply gram_det _ ind
    rw [← lift_gram,hz,Int.cast_zero]
  · have pick : U * Aᵀ = Cᵀ := pick_rows Aᵀ e
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, pick]
    exact integral_project A C B eq

def modMatrix (A : Matrix m n ℤ) (p : ℕ) := A.map (Int.castRingHom (ZMod p))

theorem certificate_mod {A P : Matrix m n ℤ} {D : ℤ}
    (h : P * (Aᵀ * A) = D • A) {p : ℕ} [Fact p.Prime] (good : ¬p ∣ D.natAbs) :
    GramSafe (modMatrix A p) := by
  have hd : (D : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hc
    exact good (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hc)
  let φ := Int.castRingHom (ZMod p)
  have e : modMatrix P p * ((modMatrix A p)ᵀ * modMatrix A p) = (D : ZMod p) • modMatrix A p := by
    have h₁ := congrArg (fun M : Matrix m n ℤ => M.map φ) h
    rw [Matrix.map_mul, Matrix.map_mul] at h₁
    refine h₁.trans ?_
    ext i j
    exact map_mul φ _ _
  refine ⟨(D : ZMod p)⁻¹ • modMatrix P p,?_⟩
  rw [Matrix.smul_mul, e, inv_smul_smul₀ hd]

end GIE.Transport
