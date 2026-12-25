module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.System

@[expose] public section

/-!
# The unified arrow conversion of PP 6·11 (`lem::convert`)
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Central
open GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Subfields
open GI.Auxiliary.Projection
open GI.FiniteAlgebra GI.Position.Batches Module Matrix MulOpposite
open scoped Kronecker

section SemisimpleCase

variable {F G I Z : Type} [Field F] [Group G] [Finite F]
variable {B : CenterData F G I} {σ : RightAction G Z} {c : Z → I}
variable (L : LinearLeaves B σ c)

/-- Case 2 of PP 6·11 `lem::convert`: when `L.sub z₀` is semisimple (`Ring.jacobson = ⊥`),
take one transitive orbit `O` of primitive central idempotents `(z, a)` over `Z`, decompose
each summand `P_{z,a} ≃ Q_{z,a} ⊗_{E_{z,a}} D_{z,a}`, and extract the prescribed arrow system. -/
def convertSemisimple [Fintype Z] [DecidableEq Z] {z₀ : Z}
    (h₀ : Ring.jacobson (L.sub z₀) = ⊥) : ArrowSystem B L :=
  letI : ∀ z, IsSemisimpleRing (L.sub z) := isSemisimple_all L h₀
  convertSemisimpleAux L z₀

/-- PP 6·11 `lem::convert`: convert any transitive linear leaf system over `CenterData` into
a unified transitive `ArrowSystem` (splitting on whether the Jacobson radical vanishes). -/
def convert [Fintype Z] [DecidableEq Z] [Nonempty Z] : ArrowSystem B L :=
  let z₀ : Z := Classical.arbitrary Z
  if h₀ : Ring.jacobson (L.sub z₀) = ⊥ then
    convertSemisimple L h₀
  else
    convertRadical L h₀

end SemisimpleCase

end GI.Auxiliary.SingleExponential.Components.Synchronization
