module

public import GITheory.Auxiliary.SingleExponential.Operators.Fixed

@[expose] public section

/-!
# The singular kernel by linear preimage

Test the entire coefficient algebra on the source vector. Taking the
linear preimage of the enlarged left cyclic space also keeps the
noninvertible intertwiners.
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

def Anchor.point (x : V) : C →ₗ[k] V :=
  (LinearMap.applyₗ (R := k) (M₂ := V) x).comp
    ((opLinearEquiv k).symm.toLinearMap.comp (actionOver k P.post).toLinearMap)

namespace Probe

variable {P} (T : Probe P)

theorem at_source (x : V) :
    ((T.algebra x).restrictScalars k).toSubmodule =
      (evaluate (algebraOver k T.E) x).range.comap (P.point k x) := by
  ext a
  exact (T.mem_algebra a).trans (space_over k T.E _ _).symm

end Probe

theorem restricted_top (D : Subalgebra K C) :
    D.restrictScalars k = ⊤ ↔ D = ⊤ :=
  ⟨fun h => top_unique fun a _ => show a ∈ D.restrictScalars k by rw [h]; trivial,
    fun h => h ▸ Subalgebra.restrictScalars_top _⟩

end GI.Auxiliary.SingleExponential.Operators
