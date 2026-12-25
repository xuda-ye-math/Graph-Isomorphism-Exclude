module

public import Isomorphism.First.Quartic.First.Short

@[expose] public section

/-!
# Physical entries to the ordinary frame program

Only the selected terminal partition and the one-coordinate frame
are supplied by the caller. In particular, an arbitrary additional
action with the same kernel need not be recovered from the packet.
-/

namespace GI.Quartic.Large

open GI.Faithful
open GI.Graph.FirstPlans.Alternative.Promoted (prefixSelector)

inductive Entry {d : ℕ} : {j : Internal d} → Ordinary.Frame j → Prop where
  | whole (j : Internal d) : Entry (Ordinary.whole j)
  | cut (hd : 5 ≤ d) (x : Faithful.Input d) (hs : 1 < x.degree) :
      Entry (prefixSelector.choose hd x hs).frame

end GI.Quartic.Large
