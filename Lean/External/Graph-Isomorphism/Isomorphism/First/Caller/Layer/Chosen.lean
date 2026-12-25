module

public import GIMachine.First.Least.Program
public import Isomorphism.First.Caller.Layer.Choice

@[expose] public section

/-!
# Instantiating the local parent-map primitive

The output of the bit program is the literal legend of the layer
used by the hierarchy. No permutation of the parent indices is needed.
-/

namespace GI.RAM.First.Least

noncomputable def choice : GI.Graph.FirstPlans.Frame.Layers.Choice where
  program := program
  A := A
  b := E
  run := by
    intro k G _ n ρ gs hg hn s hl hh
    have h := Least.run k ρ gs hg hn s hl hh
    unfold size at h
    exact h

end GI.RAM.First.Least
