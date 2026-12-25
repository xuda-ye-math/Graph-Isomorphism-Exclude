module

public import GITheory.LogSquared.Models.EntryMap

@[expose] public section

/-!
# Entrywise transport of alternating and Hermitian matrix groups
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open _root_.CFSG.Open

variable {K : Type} [Field K] (e : F ≃+* K) (n q : ℕ)

def gram (n : ℕ) (F : Type) [Field F] : Matrix (Pair n) (Pair n) F :=
  fromBlocks 0 1 (-1) 0

theorem map_gram : (gram n F).map e = gram n K := by
  ext i j
  cases i <;> cases j <;> simp [gram, Matrix.one_apply]

include e

theorem map_sp : Nonempty (StatedSp n F ≃* StatedSp n K) := by
  apply equivalent (GeneralLinearGroup.mapEquiv _ e)
  refine matrix_change e (fun A => Aᵀ * gram n F * A = gram n F)
    (fun A => Aᵀ * gram n K * A = gram n K) ?_
  intro A
  rw [entry_eq e, Matrix.map_mul, Matrix.map_mul, map_gram]
  rfl

theorem map_su : Nonempty (StatedSU n q F ≃* StatedSU n q K) := by
  apply equivalent (GeneralLinearGroup.mapEquiv _ e)
  refine matrix_change e (fun A => A.det = 1 ∧ (A.map (· ^ q))ᵀ * A = 1)
    (fun A => A.det = 1 ∧ (A.map (· ^ q))ᵀ * A = 1) ?_
  intro A
  have hp : ((A.map (· ^ q))ᵀ).map e = ((A.map e).map (· ^ q))ᵀ := by
    ext i j
    simp
  apply and_congr
  · rw [← RingEquiv.mapMatrix_apply, ← e.map_det, ← map_one e, e.injective.eq_iff]
  · rw [entry_eq e, Matrix.map_mul, hp]
    rw [← RingEquiv.mapMatrix_apply e 1, map_one]

end GI.LogSquared.Models

