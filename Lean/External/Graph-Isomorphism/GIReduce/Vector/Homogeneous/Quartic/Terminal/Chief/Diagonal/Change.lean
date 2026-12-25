module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Diagonal.Extension

@[expose] public section

/-!
# Comparing the changed and native slot maps

The scalar extension is taken over the commutant field itself.
Conjugating the extended endomorphism back to its standard Fin
coordinates therefore recovers exactly the original operator.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose.Diagonal

open Module GI.FiniteAlgebra GI.Vector.Affine.Frame
open FourthPower
open scoped TensorProduct

variable {K U : Type} [Field K] [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] [Nontrivial U] {n : ℕ}
    (f : End K (Fin n → K) →ₐ[K] End K U)

private theorem native_conj (A : End K (Fin n → K)) :
    (Isotropic.e K K n).conj (A.baseChange K) = A := by
  rw [Isotropic.e_conj]
  have e : (LinearMap.toMatrix' A).map (algebraMap K K) = LinearMap.toMatrix' A := by
    ext i j
    rfl
  rw [e,Matrix.toLin'_toMatrix']

theorem native_action (A : End K (Fin n → K)) (x : U) :
    (TensorProduct.lid K U).symm (f A x) =
      changeMap K f A ((TensorProduct.lid K U).symm x) := by
  have h := changeMap_apply K f A
  rw [native_conj] at h
  rw [h,TensorProduct.lid_symm_apply,TensorProduct.lid_symm_apply,LinearMap.baseChange_tmul]

theorem native_fourth (a : End K (Space K (Fin n → K))) :
    LinearEquiv.conjAlgEquiv K (fourth K (TensorProduct.lid K U).symm) (onFourth f a) =
      onFourth (changeMap K f) a := by
  let e := fourth K (TensorProduct.lid K U).symm
  apply LinearMap.ext
  intro w
  obtain ⟨z,rfl⟩ := e.surjective w
  change e (onFourth f a (e.symm (e z))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact fourth_transport f (changeMap K f) (TensorProduct.lid K U).symm (native_action f) a z

end GI.Vector.Coordinates.Decompose.Diagonal

