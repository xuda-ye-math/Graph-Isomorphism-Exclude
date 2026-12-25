module

public import GITheory.Auxiliary.SingleExponential.Central.Tensor
public import Mathlib.LinearAlgebra.Matrix.Permutation

@[expose] public section

/-!
# Moving the tensor coordinates by a permutation

A relabelling may apply a further local basis permutation before placing
each coordinate. The permutation matrix for this relabelling conjugates
the one-factor operator to the one in the destination slot.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Matrix.GeneralLinearGroup

variable {F I J K : Type} [Field F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

namespace Tensor

section

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (σ : Equiv.Perm I) (u : I → Equiv.Perm J)

def move : Equiv.Perm (I → J) where
  toFun r i := u (σ.symm i) (r (σ.symm i))
  invFun r i := (u i).symm (r (σ i))
  left_inv r := funext fun i => by simp
  right_inv r := funext fun i => by simp

theorem move_at (r : I → J) (i : I) : move σ u r (σ i) = u i (r i) := by
  change u (σ.symm (σ i)) _ = _
  rw [Equiv.symm_apply_apply]

theorem move_one : move (1 : Equiv.Perm I) (fun _ => (1 : Equiv.Perm J)) = 1 := by
  ext r i
  rfl

theorem move_mul (τ : Equiv.Perm I) (v : I → Equiv.Perm J) :
    move (σ*τ) (fun i => u (τ i) * v i) = move σ u * move τ v := by
  ext r j
  obtain ⟨i,rfl⟩ := (σ*τ).surjective j
  rw [move_at,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,move_at,move_at]

end

def permutation (F : Type) [Field F] : Equiv.Perm I →* GL I F :=
  Matrix.permMatrixHom.toHomUnits

theorem permutes (σ : Equiv.Perm I) (A : GL I F) (s t : I) :
    MulAut.conj (permutation F σ) A (σ s) (σ t) = A s t := by
  rw [MulAut.conj_apply,← map_inv,Units.val_mul,Units.val_mul]
  change (((σ⁻¹).toPEquiv.toMatrix : Matrix I I F) * A.val *
    (((σ⁻¹)⁻¹).toPEquiv.toMatrix : Matrix I I F)) (σ s) (σ t) = _
  rw [inv_inv,PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv,
    Matrix.submatrix_apply,Matrix.submatrix_apply,Equiv.Perm.inv_def]
  simp

theorem conjugate (σ : Equiv.Perm I) (u : I → Equiv.Perm J) (i : I) (A B : GL J F)
    (h : ∀ x y, B (u i x) (u i y) = A x y) :
    MulAut.conj (permutation F (move σ u)) (slot i A) = slot (σ i) B := by
  apply Units.ext
  ext s t
  obtain ⟨s,rfl⟩ := (move σ u).surjective s
  obtain ⟨t,rfl⟩ := (move σ u).surjective t
  rw [permutes,entry,entry]
  apply Fintype.prod_equiv σ
  intro j
  rw [move_at,move_at]
  by_cases e : j = i
  · subst j
    rw [Pi.mulSingle_eq_same,Pi.mulSingle_eq_same,h]
  rw [Pi.mulSingle_eq_of_ne e,Pi.mulSingle_eq_of_ne (σ.injective.ne e),Units.val_one,
    Matrix.one_apply,Matrix.one_apply]
  simp only [Equiv.apply_eq_iff_eq]

end Tensor

end GI.Auxiliary.SingleExponential.Central
