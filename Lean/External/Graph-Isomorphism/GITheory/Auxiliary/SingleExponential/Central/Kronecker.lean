module

public import GITheory.Auxiliary.SingleExponential.Central.Extension
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

/-!
# Tensoring a prescribed-character action with an ordinary action

Each tensor embedding carries scalar matrices to scalar matrices.
Consequently the second action on lift-matrix classes is well-defined.
The first action uses ordinary matrices on the new tensor coordinates.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Matrix.GeneralLinearGroup

variable {F I J K : Type} [Field F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

namespace Tensor

open scoped Kronecker

def twoRows : GL I F × GL J F →* Matrix (I × J) (I × J) F where
  toFun x := x.1.val ⊗ₖ x.2.val
  map_one' := Matrix.one_kronecker_one
  map_mul' _ _ := Matrix.mul_kronecker_mul _ _ _ _

abbrev two : GL I F × GL J F →* GL (I × J) F := twoRows.toHomUnits

def left (J : Type) [Fintype J] [DecidableEq J] : GL I F →* GL (I × J) F :=
  two.comp (MonoidHom.inl _ _)

def right (I : Type) [Fintype I] [DecidableEq I] : GL J F →* GL (I × J) F :=
  two.comp (MonoidHom.inr _ _)

theorem together (A : GL I F) (B : GL J F) :
    left J A * right I B = two (A,B) := by
  change two (A,1) * two (1,B) = _
  rw [← map_mul,Prod.mk_mul_mk,mul_one,one_mul]

theorem left_scalar (J : Type) [Fintype J] [DecidableEq J] (c : Fˣ) :
    left J (scalar I c) = scalar (I × J) c := by
  apply Units.ext
  change Matrix.scalar I c.val ⊗ₖ (1 : Matrix J J F) = Matrix.scalar _ c.val
  rw [Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal,Matrix.smul_kronecker,
    Matrix.one_kronecker_one,Matrix.smul_one_eq_diagonal,Matrix.scalar_apply]

theorem right_scalar (I : Type) [Fintype I] [DecidableEq I] (c : Fˣ) :
    right I (scalar J c) = scalar (I × J) c := by
  apply Units.ext
  change (1 : Matrix I I F) ⊗ₖ Matrix.scalar J c.val = Matrix.scalar _ c.val
  rw [Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal,Matrix.kronecker_smul,
    Matrix.one_kronecker_one,Matrix.smul_one_eq_diagonal,Matrix.scalar_apply]

theorem two_conj (A : GL I F) (B : GL J F) (C : GL I F) :
    MulAut.conj (two (A,B)) (left J C) = left J (MulAut.conj A C) := by
  change two (A,B) * two (C,1) * (two (A,B))⁻¹ = two (A * C * A⁻¹,1)
  rw [← map_inv,← map_mul,← map_mul]
  change two (A * C * A⁻¹,B * 1 * B⁻¹) = _
  rw [mul_one,mul_inv_cancel]

end Tensor

namespace Extension

open Tensor

variable {E G A : Type} [Group E] [Group G] [Group A] (D : Extension F E G)

def enlarge (I : Type) [Fintype I] [DecidableEq I] : D.Class J →* D.Class (I × J) :=
  QuotientGroup.lift _ ((D.bundle _).comp ((MonoidHom.fst _ _).prod
    ((right I).comp (MonoidHom.snd _ _)))) (by
      rintro _ ⟨z,rfl⟩
      apply MonoidHom.mem_ker.mpr
      change D.pair z.val (right I (scalar J (D.χ z))) = _
      rw [right_scalar,diagonal_one])

def tensor (B : GL I F) (z : D.Class J) :=
  D.pair 1 (left J B) * D.enlarge I z

theorem tensor_pair (B : GL I F) (x : E) (C : GL J F) :
    D.tensor B (D.pair x C) = D.pair x (two (B,C)) := by
  change D.pair 1 (left J B) * D.pair x (right I C) = _
  rw [pair_mul,one_mul,together]

def combine (B : A →* GL I F) (s : A →* D.Class J) : A →* D.Class (I × J) where
  toFun a := D.tensor (B a) (s a)
  map_one' := by rw [map_one,map_one,tensor,map_one,map_one,pair_one,one_mul]
  map_mul' a b := by
    rw [map_mul,map_mul]
    obtain ⟨⟨x,C⟩,hx⟩ := QuotientGroup.mk'_surjective (D.diagonal J).range (s a)
    obtain ⟨⟨y,U⟩,hy⟩ := QuotientGroup.mk'_surjective (D.diagonal J).range (s b)
    change D.pair x C = _ at hx
    change D.pair y U = _ at hy
    rw [← hx,← hy,pair_mul,tensor_pair,tensor_pair,tensor_pair,pair_mul,← map_mul two]
    rfl

theorem combine_down (B : A →* GL I F) (s : A →* D.Class J) :
    (D.down _).comp (D.combine B s) = (D.down _).comp s := by
  apply MonoidHom.ext
  intro a
  change D.down _ (D.tensor (B a) (s a)) = D.down _ (s a)
  obtain ⟨⟨x,C⟩,e⟩ := QuotientGroup.mk'_surjective (D.diagonal J).range (s a)
  change D.pair x C = _ at e
  rw [← e,tensor_pair,down_pair,down_pair]

end Extension

end GI.Auxiliary.SingleExponential.Central
