module

public import Isomorphism.First.Quartic.Ordinary.LayerRoute.Run
public import GIMachine.Quartic.Affine.Probe.Result
public import GIMachine.Quartic.Affine.TopOnly.Result

@[expose] public section

/-!
# A replay machine for every ordinary affine leaf

The cap comparison, top-kernel test and ordered lift are supplied by
the verified algorithms on affine packets.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route

open GI.RAM.First.Quartic.Inflation.Affine

theorem replay (k : ℕ) : Replay k :=
  replay_of Probe.computes TopOnly.tests TopOnly.pulls k

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Route
