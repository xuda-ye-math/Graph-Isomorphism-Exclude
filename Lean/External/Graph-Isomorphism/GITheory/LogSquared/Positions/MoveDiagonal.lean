module

public import GITheory.LogSquared.Positions.MoveAlternating
public import Mathlib.LinearAlgebra.Matrix.Permutation

@[expose] public section

/-!
# Independent four-dimensional blocks and even permutations of packets
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
namespace Pack
open Matrix Equiv GI.ClassicalGroup
open scoped MatrixGroups
variable {F E T : Type} [Field F] [Field E] [Group T] {r n : ℕ}

abbrev Four := Pair 2
abbrev Rows (r : ℕ) := Four × Fin r

def diag (r : ℕ) :
    (Fin r → SpecialLinearGroup Four F) →* SpecialLinearGroup (Rows r) F :=
  MonoidHom.mk' (fun g => ⟨blockDiagonal (fun i => (g i).val),by
    rw [det_blockDiagonal]
    exact Finset.prod_eq_one fun i _ => (g i).property⟩) (by
      intro x y
      exact Subtype.ext (blockDiagonal_mul (fun i => (x i).val) (fun i => (y i).val)))

theorem diag_injective : Injective (diag (F := F) r) := by
  intro x y he
  have h : blockDiagonal (fun i => (x i).val) = blockDiagonal (fun i => (y i).val) :=
    congrArg Subtype.val he
  exact funext fun i => Subtype.ext (congrFun (blockDiagonal_injective h) i)

def shuffle (σ : Perm (Fin r)) : Perm (Rows r) :=
  prodCongrRight (fun _ : Four => σ)

def mover (F : Type) [Field F] (σ : Perm (Fin r)) : SpecialLinearGroup (Rows r) F :=
  ⟨(shuffle σ.symm).permMatrix F,by
    have h : Perm.sign (shuffle σ.symm) = 1 := by
      rw [shuffle,Perm.sign_prodCongrRight,Finset.prod_const,Finset.card_univ]
      change Perm.sign σ.symm ^ 4 = 1
      rw [show 4 = 2*2 by decide,pow_mul,Int.units_sq]
    rw [det_permutation,h]
    simp⟩

theorem shift (σ : Perm (Fin r)) (v : Fin r → SpecialLinearGroup Four F) :
    MulAut.conj (mover F σ) (diag r v) = diag r (v ∘ σ.symm) := by
  rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  change (shuffle σ.symm).toPEquiv.toMatrix * blockDiagonal (fun i => (v i).val) =
    blockDiagonal (fun i => (v (σ.symm i)).val) * (shuffle σ.symm).toPEquiv.toMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv]
  ext ⟨x,i⟩ ⟨y,j⟩
  change (if σ.symm i = j then (v (σ.symm i)).val x y else 0) =
    if i = σ j then (v (σ.symm i)).val x y else 0
  simp only [σ.symm_apply_eq]

theorem shift_one (σ : Perm (Fin r)) (i : Fin r) (x : SpecialLinearGroup Four F) :
    MulAut.conj (mover F σ) (diag r (Pi.mulSingle i x)) = diag r (Pi.mulSingle (σ i) x) := by
  rw [shift]
  apply congrArg (diag r)
  funext j
  simp only [Function.comp_apply,Pi.mulSingle_apply,σ.symm_apply_eq]

end Pack
end Movement

end GI.LogSquared.Positions
end

