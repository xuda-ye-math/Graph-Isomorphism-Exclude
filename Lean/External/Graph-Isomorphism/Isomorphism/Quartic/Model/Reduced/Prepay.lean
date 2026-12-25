module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.Quartic.Model.Reduced.Transfer
public import GIReduce.Bound.Enumeration.Ordinary.Prepay

@[expose] public section

/-!
# One initial work charge on hard histories

The hard query first changes the degree-dependent call allowance.
It then gains a fixed work allowance. Neither operation inserts a
visible question. The local cost increases exactly once, even on a
history containing many replies.
-/

namespace GI.Enumeration.Exact.Funding

open GI.Faithful GI.Faithful.Ordinary GI.Quartic.Large.Replay
open GI.Quartic.Large.Linear (Visit)

variable {d : ℕ} {j : Internal d} {F : Frame j} {p q : Rules}
    {v out u : Bits}

def unpaid (f : GI.Quartic.Large.Linear.Answers F (prepaid q)) (z : F.Request q) :=
  f (prelabel F z)

theorem prelabel_visit (f : GI.Quartic.Large.Linear.Answers F (prepaid q)) (x : Task F q) :
    Visit f v out u (x.reindex (prelabel F)) ↔ Visit (unpaid f) v out u x := by
  induction x generalizing u with
  | done => rfl
  | charge _ _ ih => exact ih
  | ask z next ih =>
    change ((_ ∧ _) ∨ Visit f v out _ (Query.reindex (prelabel F)
      (next (f (prelabel F z))))) ↔ _
    exact or_congr Iff.rfl (ih _)

namespace SameScope

variable (h : SameScope p q) (f : GI.Quartic.Large.Linear.Answers F (prepaid q))

def credited (x : Task F p) : Task F (prepaid q) :=
  .charge (GI.Enumeration.workScale d) (Query.reindex (prelabel F) (x.reindex (h.relabel F)))

theorem credited_expand {hd : 5 ≤ d} (A : Ordinary.Exact.Residual p d hd)
    (he : F.Exact) (hh : F.Hard hd (prepaid q)) :
    (prefund (h.transfer A)).expand j F he hh =
      h.credited (A.expand j F he (h.obstructed F (original F hh))) := rfl

theorem credited_visit (x : Task F p) :
    Visit f v out u (h.credited x) ↔ Visit (h.restrict (unpaid f)) v out u x :=
  (prelabel_visit f (x.reindex (h.relabel F))).trans (h.visit (unpaid f) x)

theorem credited_cost (x : Task F p) :
    (h.credited x).localCost f = GI.Enumeration.workScale d + x.localCost (h.restrict (unpaid f)) :=
  congrArg (GI.Enumeration.workScale d + ·) ((Query.reindex_cost (prelabel F) f
    (x.reindex (h.relabel F))).trans (h.cost (unpaid f) x))

theorem credited_good (hf : ∀ z : F.Request (prepaid q), z.val.Good (f z)) :
    ∀ z : F.Request p, z.val.Good (h.restrict (unpaid f) z) :=
  fun z => hf (prelabel F (h.relabel F z))

end SameScope
end GI.Enumeration.Exact.Funding
