module

public import Isomorphism.SingleExponential.Auxiliary.Refinement.Install
public import Isomorphism.SingleExponential.Auxiliary.SmallTable.Solver
public import Isomorphism.SingleExponential.Ordinary.Install

@[expose] public section

/-!
# Reduction to a single component procedure

The first quotient and every higher quotient use the same component
procedure. Their movement tables are evaluated by the installed
faithful table algorithm, including when there are no letters.
The remaining hypothesis asks for a uniform implementation of the
joint component comparison at a single fixed rate.
-/

noncomputable section
set_option autoImplicit false

namespace GI.SingleExponential

open GI.RAM.Auxiliary.SingleExponential
open Double.Site.Prepared.Reduction

variable {c : ℕ} (hc : 2 ≤ c) (E : Engine c)

def fromComponents : Solver := (E.tests SmallTable.solver hc).process.solver

theorem physical_components (he : E.Renders) : Physical (fromComponents hc E) :=
  E.physical SmallTable.solver hc he

include hc in
theorem of_component_engine (h : GI.CFSG) (he : E.Renders) : UniformSingleExponentialGI :=
  of_physical_auxiliary h.factors _ (physical_components hc E he)

end GI.SingleExponential
