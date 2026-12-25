module

public import Mathlib.RingTheory.TensorProduct.Free

@[expose] public section

/-!
# Standard coordinates after extension of scalars

The coordinate equivalence carries the extension of every matrix
to its entrywise image in the larger field.
-/

noncomputable section

namespace GI.Vector.Coordinates.Isotropic

open Module
open scoped TensorProduct

variable (K E : Type) [Field K] [Field E] [Algebra K E] (d : ℕ)

def e : (E ⊗[K] (Fin d → K)) ≃ₗ[E] (Fin d → E) :=
  (Algebra.TensorProduct.basis E (Pi.basisFun K (Fin d))).equivFun

@[simp] theorem e_tmul (x : E) (v : Fin d → K) (i : Fin d) :
    e K E d (x ⊗ₜ[K] v) i = x * algebraMap K E (v i) := by
  simp [e, Basis.equivFun_apply]

theorem e_conj (A : End K (Fin d → K)) :
    (e K E d).conj (A.baseChange E) =
      Matrix.toLin' ((LinearMap.toMatrix' A).map (algebraMap K E)) := by
  rw [← LinearMap.toMatrix_eq_toMatrix', ← LinearMap.toMatrix_baseChange,
    LinearMap.toMatrix, LinearEquiv.trans_apply, Matrix.toLin'_toMatrix']
  rfl

end GI.Vector.Coordinates.Isotropic
