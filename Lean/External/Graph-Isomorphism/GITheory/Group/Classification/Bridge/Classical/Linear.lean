module

public import GITheory.Group.Classification.Bridge.Classical.Closure
public import GITheory.Group.Classification.Estimate

@[expose] public section

/-!
# The native special linear and symplectic witnesses

The linear degree parameter is shifted by two in `ProjectiveLinear`.
The standard alternating matrix in the native witness is the negative
of `Matrix.J`, and the transpose acts on the left.
-/

namespace GI.Simple.ClassicalBridge

open Matrix
open scoped MatrixGroups

variable {T : Type*} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
  {n : ℕ} {K : Type} [Field K] [Finite K]

theorem linear (hn : 2 ≤ n)
    (h : Nonempty (T ≃* projective (Subgroup.closure
      {g : GL (Fin n) K | g.val.det = 1}))) :
    ProjectiveLinear.{_,0} T := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨m,K,inferInstance,inferInstance,?_⟩
  refine matrix_center_quotient SpecialLinearGroup.coeMonoidHom
    SpecialLinearGroup.coeMonoidHom_injective (fun g => g.det = 1) ?_ h
  exact fun g => ⟨fun ⟨x,hx⟩ => hx ▸ x.property,fun hx => ⟨⟨g,hx⟩,rfl⟩⟩

omit [Finite K] in
theorem symplectic_iff (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) :
    g ∈ symplecticGroup (Fin n) K ↔
      gᵀ * Matrix.fromBlocks 0 1 (-1) 0 * g = Matrix.fromBlocks 0 1 (-1) 0 := by
  have hj : (Matrix.fromBlocks 0 1 (-1) 0 :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = -J (Fin n) K := by
    simp [J,Matrix.fromBlocks_neg]
  rw [SymplecticGroup.mem_iff',hj,Matrix.mul_neg,Matrix.neg_mul,neg_inj]

theorem symplectic (hn : 2 ≤ n)
    (h : Nonempty (T ≃* projective (Subgroup.closure
      {g : GL (Fin n ⊕ Fin n) K |
        g.valᵀ * Matrix.fromBlocks 0 1 (-1) 0 * g.val = Matrix.fromBlocks 0 1 (-1) 0}))) :
    ProjectiveSymplectic.{_,0} T := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  refine ⟨m,K,inferInstance,inferInstance,?_⟩
  refine matrix_center_quotient (symplecticGroup (Fin (m+1)) K).subtype Subtype.val_injective
    (fun g => gᵀ * Matrix.fromBlocks 0 1 (-1) 0 * g = Matrix.fromBlocks 0 1 (-1) 0) ?_ h
  intro g
  rw [← symplectic_iff]
  exact ⟨fun ⟨x,hx⟩ => hx ▸ x.property,fun hx => ⟨⟨g,hx⟩,rfl⟩⟩

end GI.Simple.ClassicalBridge
