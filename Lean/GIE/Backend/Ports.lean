module

public import Isomorphism.LogSquared.LeafRAM.PairBounds
public import Isomorphism.LogSquared.ExplicitRAM.Controller

@[expose] public section

/-!
# Stateful programs on the original words

A block returns its answer in the same register, preserving the
caller's state. These contracts can therefore be used inside loops.
-/

namespace GIE.Backend

open GI GI.LogSquared GI.LogSquared.Feedback GI.LogSquared.Wide.Wire.LeafPlay
open GI.FiniteAlgebra.Transport GI.RAM.First.Quartic.Inflation

abbrev Question := Explicit.Wire.Input

structure Tables (l : ℕ) where
  solve : ∀ z : Question, Explicit.Reply z.C
  correct : ∀ z, Explicit.Complete z.C z.q.solutions (solve z)
  block : Implements l (fun z : Question => Explicit.size z.d z.C z.q) (fun z => z.d)
    (fun z => z.before) (fun z => Explicit.output z.C (solve z))

structure Leaves (l k : ℕ) where
  solve : ∀ u : Pair k, u.x.N.Clipped
  correct : ∀ u, answers (solve u).data = {g | u.x.N.action.act g u.v = u.w}
  block : Implements l Pair.size (fun u : Pair k => u.x.d)
    Pair.input (fun u => Solvable.reply u.x.act (solve u).data)

end GIE.Backend
