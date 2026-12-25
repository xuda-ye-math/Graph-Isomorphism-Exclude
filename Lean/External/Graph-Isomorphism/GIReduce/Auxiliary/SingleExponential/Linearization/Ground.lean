module

public import GIReduce.Auxiliary.SingleExponential.Linearization.Basis
public import GIReduce.Auxiliary.SingleExponential.Refinement.Ground
public import GITheory.Auxiliary.SingleExponential.Linearization.Range

@[expose] public section

/-!
# Fixed coordinates of the matrix comparison

Transport the displayed bases along the two injective maps. In
particular the charged dimension is exactly that of the augmented
space, independently of the size of the ambient matrix algebra.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Linearization

open GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Common
open Module MulOpposite GI.Auxiliary.Radical GI.Auxiliary.Residue

open GI.Auxiliary.SingleExponential.Refinement
open scoped GI.Auxiliary.SingleExponential.Linearization.Augmented

namespace Augmented

variable {F W U : Type*} [Field F] [Ring W] [Algebra F W] [AddCommGroup U] [Module F U]
    {C : Subalgebra F W} (A : Augmented C U) {n m l : ℕ}
    (u : Basis (Fin n) F U) (c : Basis (Fin m) F C) (w : Basis (Fin l) F W)

def coefficients : IndexedBasis F A.coeff.range :=
  ⟨m,c.map A.coeffEquiv.toLinearEquiv⟩

theorem coefficients_apply (i : Fin m) : ((A.coefficients c).2 i).val = A.coeff (c i) := by
  change (c.map A.coeffEquiv.toLinearEquiv i).val = _
  rw [Basis.map_apply]
  rfl

variable [IsSemisimpleRing C]

def vectors : IndexedBasis F A.embed.range :=
  ⟨n,u.map (LinearEquiv.ofInjective A.embed A.injective)⟩

theorem vectors_apply (i : Fin n) : ((A.vectors u).2 i).val = A.embed (u i) := by
  change (u.map (LinearEquiv.ofInjective A.embed A.injective) i).val = _
  rw [Basis.map_apply]
  rfl

variable [DecidableEq F]

def ground (x : U) : Ground F A.ambient W where
  V := A.embed.range
  x := ⟨A.embed x,⟨x,rfl⟩⟩
  read := A.read
  ambient := A.matrixBasis u c w
  space := A.vectors u
  residue := ⟨l,w⟩

omit [IsSemisimpleRing C] in
include u c w in
theorem finite [Finite F] : Finite A.ambient := by
  let _ := Module.Finite.of_basis (A.matrixBasis u c w).2
  exact Module.finite_of_finite F

end Augmented

end GI.Auxiliary.SingleExponential.Linearization
