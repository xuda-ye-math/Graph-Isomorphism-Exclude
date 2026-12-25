module

public import GIReduce.Bound.Enumeration.Ordinary.Exact
public import Isomorphism.First.Quartic.First.Linear.Trace

@[expose] public section

/-!
# Relabelling requests preserves physical replay

Only the evidence of the call allowance changes. The record of every
earlier reply and the next event agree bit for bit. This includes the
terminal answer and allows arbitrary charges between visible events.
-/

namespace GI.Enumeration.Exact.Funding.SameScope

open GI.Faithful GI.Faithful.Ordinary GI.Quartic.Large.Replay
open GI.Quartic.Large.Linear (Visit)

variable {d : ℕ} {j : Internal d} {F : Frame j} {p q : Rules}
    (h : SameScope p q) (f : GI.Quartic.Large.Linear.Answers F q) {v out u : Bits}

def restrict (z : F.Request p) := f (h.relabel F z)

theorem visit (x : Task F p) :
    Visit f v out u (x.reindex (h.relabel F)) ↔ Visit (h.restrict f) v out u x := by
  induction x generalizing u with
  | done => rfl
  | charge _ _ ih => exact ih
  | ask z next ih =>
    change ((_ ∧ _) ∨ Visit f v out _ (Query.reindex (h.relabel F)
      (next (f (h.relabel F z))))) ↔ _
    exact or_congr Iff.rfl (ih _)

theorem cost (x : Task F p) :
    (x.reindex (h.relabel F)).localCost f = x.localCost (h.restrict f) :=
  Query.reindex_cost (h.relabel F) f x

end GI.Enumeration.Exact.Funding.SameScope
