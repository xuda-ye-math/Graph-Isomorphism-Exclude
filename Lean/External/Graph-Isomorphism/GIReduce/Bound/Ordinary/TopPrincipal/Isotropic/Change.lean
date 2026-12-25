module

public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Intertwine
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Extending a matrix basis to the working field

The tensor extension of the endomorphism algebra is the full
endomorphism algebra of the extended space. Matrix units in a
basis of the original space give explicit preimages for surjectivity.
-/

noncomputable section

namespace GI.Vector.Coordinates.Isotropic

open Module
open scoped TensorProduct

variable {E F V W : Type} [Field E] [Field F] [Algebra E F]
    [AddCommGroup V] [Module E V] [AddCommGroup W] [Module F W]
    (t : (F ⊗[E] V) ≃ₗ[F] W)

def change (A : End E V) : End F W := (t.conjAlgEquiv F) (A.baseChange F)

theorem change_one : change t (1 : End E V) = 1 := by
  rw [change, LinearMap.baseChange_one, map_one]

theorem change_pow (A : End E V) (k : ℕ) : change t (A^k) = change t A ^ k := by
  rw [change, change, LinearMap.baseChange_pow, map_pow]

theorem change_mul (A B : End E V) : change t (A*B) = change t A * change t B := by
  rw [change, change, change, LinearMap.baseChange_mul, map_mul]

theorem change_smul (c : E) (A : End E V) :
    change t (c • A) = (algebraMap E F c) • change t A := by
  rw [change, change, LinearMap.baseChange_smul, ← algebraMap_smul F c, map_smul]

theorem Rel.extend {A B S : End E V} {c : E} (h : Rel A S B c) :
    Rel (change t A) (change t S) (change t B) (algebraMap E F c) := by
  rw [Rel, ← change_mul, ← change_mul, ← change_smul]
  exact congrArg (change t) h

theorem Rel.scale {A B S : End F W} {c : F} (h : Rel A S B c) (a : F) :
    Rel A (a • S) B c := by
  unfold Rel at *
  rw [mul_smul_comm, smul_mul_assoc, h, smul_comm]

theorem base_end (A : End E V) :
    LinearMap.tensorProductEnd E F V (1 ⊗ₜ[E] A) = A.baseChange F := by
  change (1 : F) • A.baseChange F = A.baseChange F
  exact one_smul _ _

variable [FiniteDimensional E V]

theorem end_bijective :
    Function.Bijective (LinearMap.tensorProductEnd E F V) := by
  let b := finBasis E V
  let f := (LinearMap.tensorProductEnd E F V).toLinearMap
  let d := Algebra.TensorProduct.basis F b.end
  let e := d.equiv (Algebra.TensorProduct.basis F b).end (Equiv.refl _)
  have he : f = e.toLinearMap := by
    apply d.ext
    intro i
    dsimp only [e]
    rw [LinearEquiv.coe_toLinearMap, Basis.equiv_apply, Equiv.refl_apply]
    dsimp only [d]
    rw [Algebra.TensorProduct.basis_apply]
    exact (base_end (b.end i)).trans (b.baseChange_end F i)
  change Function.Bijective f
  rw [he]
  exact e.bijective

variable {I : Type}

def matrixBasis (B : Basis I E (End E V)) : Basis I F (End F W) :=
  ((Algebra.TensorProduct.basis F B).map
    (AlgEquiv.ofBijective _ end_bijective).toLinearEquiv).map (t.conjAlgEquiv F).toLinearEquiv

theorem matrixBasis_apply (B : Basis I E (End E V)) (i : I) :
    matrixBasis t B i = change t (B i) := by
  rw [matrixBasis, Basis.map_apply, Basis.map_apply, Algebra.TensorProduct.basis_apply]
  exact congrArg (t.conjAlgEquiv F) (base_end (B i))

end GI.Vector.Coordinates.Isotropic
