module

public import Isomorphism.First.Quartic.Terminal.Reduce
public import Isomorphism.First.Quartic.Terminal.Route
public import Isomorphism.First.Quartic.TerminalPad.Transform
public import Isomorphism.First.Quartic.TerminalLifts.Transforms

@[expose] public section

/-!
# The point leaf of a bounded label scheme

The caller supplies a single word containing the two sets of generators,
the scale, the shared actions, the point and the live rectangle. The local
program computes every transporter, ordered lift and cache entry itself.
Its only oracle calls are those made by the semantic point solver.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Active.Terminal.TerminalInput

theorem run : Executes :=
  complete (fill (Cluster.run TerminalLifts.reachable TerminalLifts.count TerminalLifts.choice))
    padded_transform

end GI.Graph.FirstPlans.Frame.Layers.Active.Terminal.TerminalInput
