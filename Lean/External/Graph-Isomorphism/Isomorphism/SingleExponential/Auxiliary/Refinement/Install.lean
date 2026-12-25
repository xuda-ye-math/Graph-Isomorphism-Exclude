module

public import Isomorphism.SingleExponential.Auxiliary.Refinement.RegularRun
public import Isomorphism.SingleExponential.Auxiliary.Refinement.MatrixRun
public import Isomorphism.SingleExponential.Auxiliary.Layers.Process

@[expose] public section

/-!
# One uniform component algorithm suffices for all layers

Both tests use one common program and rate. The small table service
handles movements on the faithful letters. No external layer scan,
matrix realization or balanced history is requested.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Layers GI.Auxiliary.SingleExponential.Forest
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.Common.Regular
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
attribute [local instance] GI.Auxiliary.Projection.Common.finite
open GI.Auxiliary.SingleExponential.Model GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection Module MulOpposite
open GI.Auxiliary.SingleExponential.Refinement

namespace Reduction.Engine

variable {c : ℕ} (S : SmallTable.Solver) (hc : 2 ≤ c) (E : Engine c)

def tests : Tests c where
  base := E.first S hc
  higher := (E.higher S hc).run

theorem renders (he : E.Renders) : (E.tests S hc).Renders where
  base h := E.firstReport S hc he h
  higher h _ hj lt v := (E.higher S hc).report (E.higherReport S hc he) h hj lt v

theorem physical (he : E.Renders) : Physical (E.tests S hc).process.solver :=
  (E.tests S hc).physical (E.renders S hc he)

end Reduction.Engine

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
