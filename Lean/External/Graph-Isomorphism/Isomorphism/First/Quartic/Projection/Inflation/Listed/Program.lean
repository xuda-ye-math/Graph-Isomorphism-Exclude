module

public import Isomorphism.First.Quartic.Projection.Inflation.Listed.Assemble
public import Isomorphism.First.Quartic.Projection.Listed.Compute

@[expose] public section

/-!
# Listed steps in the ordinary inflation walk

The input supplies the two slice lists and the upper paired result.
A single bit program handles every degree and every interval meeting
the listing bound.
-/

namespace GI.RAM.QuarticProjection.Inflation.Marked

open Formula

theorem word : Word Request.ports Request.output :=
  Request.assemble (Listed.custom_word Request.M Request.L Request.vertex
    Request.custom Request.start Request.visits)

theorem program (k i : ℕ) : Nonempty (ListedProgram k i) :=
  Request.compile k i word

end GI.RAM.QuarticProjection.Inflation.Marked
