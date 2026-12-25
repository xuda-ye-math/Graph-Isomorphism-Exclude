module

public import Isomorphism.First.Quartic.Projection.Inflation.Linear.Solvable
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.First.Enumeration.Projection.Inflation.Linear.Leaf
public import Isomorphism.First.Enumeration.Projection.Inflation.Linear.Service

@[expose] public section

/-!
# From numbered affine transport to the solvable singleton service
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Linear

open GI.Faithful GI.Faithful.Layer ShortRead Formula
open GI.RAM.First.Quartic.Inflation.Solvable (Solver siteAnswer)

variable {α : Type} {Γ : Context α} {d N : α → ℕ} {t : ∀ z, TopQuestion (d z)}
    {B U : ∀ z, Slice (t z).J} {j : ∀ z, Fin (t z).q}
    {a : ∀ z, GeneratorCoset ((t z).Source × (t z).Source)}

def enumerationSolvable (k i : ℕ) (solve : Solver) : EnumerationSolvableLeaf k i :=
  SolvableCall.enumerationLeaf k i (SolvableCall.answer solve)

end GI.RAM.QuarticProjection.Inflation.Linear
