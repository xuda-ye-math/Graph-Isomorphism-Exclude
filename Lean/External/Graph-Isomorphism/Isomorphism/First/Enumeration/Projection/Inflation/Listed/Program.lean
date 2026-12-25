module

public import Isomorphism.First.Quartic.Projection.Inflation.Listed.Program
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.First.Enumeration.Projection.Inflation.Listed.Assemble
public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Interface

@[expose] public section

/-!
# Listed steps in the ordinary inflation walk
-/

namespace GI.RAM.QuarticProjection.Inflation.Marked

open Formula

theorem enumerationProgram (k i : ℕ) : Nonempty (EnumerationListedProgram k i) :=
  Request.enumerationCompile k i word

end GI.RAM.QuarticProjection.Inflation.Marked
