module

public import Isomorphism.SingleExponential.Chief.Render.Answer
public import Isomorphism.SingleExponential.Chief.Render.Routes
public import Isomorphism.SingleExponential.Chief.Render.Solution
public import Isomorphism.SingleExponential.Chief.Render.Installed

@[expose] public section

/-!
# The mixed branch at every listed coset representative

The row stabilizer supplies the generators. Each generator of the
ambient roster has its own lift, so the comparison can read every
matrix before restricting the answer to the specified subgroup.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
attribute [local irreducible] Frame.Chief.letterCount

set_option maxHeartbeats 800000 in
theorem branch_visible {aux : GI.RAM.Auxiliary.SingleExponential.Solver}
    (u : GI.RAM.Auxiliary.SingleExponential.Physical aux) : BranchVisible aux := by
  intro α Γ d z _ w r hr g hg
  have h := w.parsed r hr
  have s := w.generators r hr
  have a := h.indexed s g
  exact (h.allRoutes s g a).elim fun f hf => h.withLifts u s g hg a (h.lifts s g f hf)

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
