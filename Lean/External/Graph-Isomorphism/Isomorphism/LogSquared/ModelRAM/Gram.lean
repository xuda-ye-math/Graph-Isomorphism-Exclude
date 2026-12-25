module

public import Isomorphism.LogSquared.ModelRAM.Omega

@[expose] public section

/-! # The symplectic matrix in consecutive coordinates -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open Matrix
open scoped MatrixGroups
open _root_.CFSG.Open
variable {u : α → Format} {n : α → ℕ}

def flatGram (b : Format) (k : ℕ) : Matrix (Fin (k+k)) (Fin (k+k)) b.K :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Models.gram k b.K)

def signedEntry (b : Format) (k x y : ℕ) : b.K :=
  if x + k = y then 1 else if y + k = x then -1 else 0

theorem gram_entry (b : Format) (k : ℕ) (i j : Fin (k+k)) :
    flatGram b k i j = signedEntry b k i.val j.val := by
  obtain ⟨i,rfl⟩ := (finSumFinEquiv (m := k) (n := k)).surjective i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := k) (n := k)).surjective j
  simp only [flatGram,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  cases i <;> cases j <;>
    simp only [Models.gram,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
      fromBlocks_apply₂₂,Matrix.zero_apply,Matrix.neg_apply,Matrix.one_apply,Fin.ext_iff,
      finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,Fin.val_castAdd,Fin.val_natAdd]
  all_goals unfold signedEntry
  all_goals split_ifs <;> first | rfl | exact neg_zero | omega

theorem gram_test (b : Format) (k : ℕ) (g : GL (Fin k ⊕ Fin k) b.K) :
    (unlabel finSumFinEquiv.symm g)ᵀ * flatGram b k * unlabel finSumFinEquiv.symm g =
      flatGram b k ↔ g.valᵀ * Models.gram k b.K * g.val = Models.gram k b.K := by
  let e := Matrix.reindexAlgEquiv b.K b.K (finSumFinEquiv (m := k) (n := k))
  rw [← e.injective.eq_iff (a := g.valᵀ * Models.gram k b.K * g.val),map_mul,map_mul]
  simp only [e,Matrix.coe_reindexAlgEquiv,← Matrix.transpose_reindex,unlabel,
    Matrix.reindex_symm,Equiv.symm_symm,flatGram]

end GI.LogSquared.Wide.Wire.ModelPlay
end
