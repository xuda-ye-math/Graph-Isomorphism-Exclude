module

public import GIReduce.Position.Batches.Mixed.Operations
public import GIReduce.Algebra.Finite.Subspace.Effective

@[expose] public section

/-!
# Instantiating the ordinary linear service

Given the coefficient field in prime-field coordinates, compute each
solvable transporter from the supplied representation and generating
list. The coordinate system may be redundant. A field basis is a
special case.
-/

namespace GI.Position.Batches.Mixed.Operations

open Module GI.FiniteAlgebra

universe u
variable (P : Type) [Fintype P] [DecidableEq P]
    {F : Type*} [Field F] [Finite F] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]

def effective (d : Coordinates (ZMod p) F) : Operations.{u} P F where
  linear := fun q => q.effective d

def ofFieldBasis {e : ℕ} (b : Basis (Fin e) (ZMod p) F) : Operations.{u} P F :=
  effective P (Coordinates.readBasis b)

end GI.Position.Batches.Mixed.Operations
