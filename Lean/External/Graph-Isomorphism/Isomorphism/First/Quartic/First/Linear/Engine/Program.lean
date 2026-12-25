module

public import Isomorphism.First.Quartic.First.Linear.Engine.Reverse
public import Isomorphism.First.Quartic.First.Linear.Engine.Traversal

@[expose] public section

/-!
# The two passes for an ordinary normal chain

Both passes start from the two visible generator lists. The return
receives the paired answer of the last slice as an additional input.
-/

namespace GI.Quartic.Large.Linear.Engine

open GI.RAM.First.Quartic.Inflation.Solvable (Solver)

theorem traversal (solve : Solver) : Traversal where
  endpoint := by
    intro phase α Γ x B T p hx hb ht h
    exact Forward.endpoint (x := x) (T := T) solve (fun i => ⟨B i,p i⟩) hx hb ht h
  carry := by
    intro phase α Γ x B T p hx hb ht h z hz hs
    exact Reverse.carry (x := x) (T := T) solve (fun i => ⟨B i,p i⟩) hx hb ht h z hz hs

end GI.Quartic.Large.Linear.Engine
