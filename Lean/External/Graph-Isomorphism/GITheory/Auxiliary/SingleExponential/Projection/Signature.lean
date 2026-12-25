module

public import GITheory.Auxiliary.SingleExponential.Projection.Change

@[expose] public section

/-!
# Ordered lift sections with defects in the prime field

The sign ambiguity is sufficient to restrict scalars without
increasing the dimension measured over the prime field.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Model

open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection
open Module MulOpposite

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]

structure Signed (ρ : ProjectiveRight F G V) extends Choice ρ where
  sign : ∀ g h, matrix (g*h) = matrix g * matrix h ∨ matrix (g*h) = -(matrix g * matrix h)

end GI.Auxiliary.SingleExponential.Model
