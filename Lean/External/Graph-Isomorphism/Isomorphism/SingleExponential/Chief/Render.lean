module

public import Isomorphism.SingleExponential.Chief.Render.Branch
public import Isomorphism.SingleExponential.Chief.Render.Bridge
public import Isomorphism.SingleExponential.Chief.Render.Cells

@[expose] public section

/-!
# Installed single-exponential chief tables

The auxiliary solver is queried through the physical two-correction
interface. The ordered chart, local replies and all transporter cells
use the original permutation numbering.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open GI.RAM.Auxiliary.SingleExponential GI.Vector.Affine

variable {aux : Solver}

theorem renders_of_physical (u : Physical aux) :
    @Renders 1 (Frame.Chief.shortCells aux) :=
  render (fixed_visible_of_branch (branch_visible u)) labels_visible

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
