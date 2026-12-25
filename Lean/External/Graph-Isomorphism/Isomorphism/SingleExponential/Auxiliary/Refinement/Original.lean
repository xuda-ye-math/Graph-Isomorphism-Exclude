module

public import Isomorphism.SingleExponential.Auxiliary.Layers.Residue
public import Isomorphism.SingleExponential.Auxiliary.History.Obstacle
public import GITheory.Auxiliary.SingleExponential.Refinement.Original

@[expose] public section

/-!
# Which residues must survive a side reduction?

Use the faithful labels at the comparison site. The projection
from the two original matrix groups preserves the exact pair
equation, including the reversal on the second group.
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

variable {w : Site} (t : w.Prepared) (r : t.Ready)

abbrev original := GI.Auxiliary.SingleExponential.Refinement.original
  (t.firstOnLabels r) (t.secondOnLabels r) (t.equation.targetUnit r)

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
