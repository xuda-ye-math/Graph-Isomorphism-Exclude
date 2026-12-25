module

public import Isomorphism.SingleExponential.Projection.ComponentEngine
public import Isomorphism.SingleExponential.Auxiliary.Components.Engine.Steps

@[expose] public section

/-!
# Reduction to full-projection paths and component synchronization

Instantiates `GI.SingleExponential.of_component_engine` with the
assembled component engine (`Part.engine`, `Part.renders`) and the
concrete small-table solver (`SmallTable.solver`). The remaining
algorithmic obligations are `Part.Paths` and `Part.Synchronize c`, each with its physical renderer.
-/

noncomputable section
set_option autoImplicit false

namespace GI.SingleExponential

open GI.RAM.Auxiliary.SingleExponential
open GI.RAM.Auxiliary.SingleExponential.Components

variable {c : ℕ} (hc : 2 ≤ c)

def fromPathsAndSynchronize (k : Part.Synchronize c) (p : Part.Paths) : Solver :=
  fromComponents hc (Part.engine k SmallTable.solver hc p)

theorem physical_paths_and_synchronize (k : Part.Synchronize c) (hk : k.Renders)
    (p : Part.Paths) (hp : p.Renders) :
    Physical (fromPathsAndSynchronize hc k p) :=
  physical_components hc (Part.engine k SmallTable.solver hc p)
    (Part.renders k hk SmallTable.solver hc p hp)

include hc in
theorem of_paths_and_synchronize (k : Part.Synchronize c) (hk : k.Renders)
    (p : Part.Paths) (hp : p.Renders) (h : GI.CFSG) : UniformSingleExponentialGI :=
  of_component_engine hc (Part.engine k SmallTable.solver hc p) h
    (Part.renders k hk SmallTable.solver hc p hp)

end GI.SingleExponential
