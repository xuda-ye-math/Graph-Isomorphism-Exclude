module

public import GITheory.Auxiliary.SingleExponential.Operators.Evaluation

@[expose] public section

/-!
# Both projection directions in the same native ring

For the second test evaluate left multiplication instead of right
multiplication. Its coefficients are still written in the original
basis, including for the full linear preimage.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

variable {K G C V : Type*} [Field K] [Group G] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V]
variable {B : Coefficients K G C} (P : Anchor B V)
open GI.Auxiliary.Projection GI.Auxiliary.Common

variable (k : Type*) [Field k] [Algebra k K] [Module k V] [IsScalarTower k K V]
variable [Algebra k C] [IsScalarTower k K C]

namespace Anchor

def leftPoint (x : V) : C →ₗ[k] V :=
  (P.flip.point k x).comp (opLinearEquiv k).toLinearMap

variable [Finite C] {H : Subgroup G} [H.Normal] (h : H ≤ B.σ.ker)

def projected (rev : Bool) : Question P := if rev then P.second h else P.first h

theorem at_left (x : V) :
    (((P.second h).D x).restrictScalars k).toSubmodule =
      (evaluate (algebraOver k (P.flip.omitted h)) x).range.comap (P.leftPoint k x) := by
  ext a
  exact ((P.flip.probe h).mem_algebra (x := x) (op a)).trans
    (space_over k (P.flip.omitted h) _ _).symm

end Anchor
end GI.Auxiliary.SingleExponential.Operators
