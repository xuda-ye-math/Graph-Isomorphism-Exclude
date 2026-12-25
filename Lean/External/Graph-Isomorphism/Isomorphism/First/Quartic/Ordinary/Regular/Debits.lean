module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Regular.Arms

@[expose] public section

/-!
# Charging the child visits of a regular fragment

The local charge used below is the one in the expanded query. A child
must occur in the actual computation, not only in an upper estimate on
the visits. The two elementary obligations are kept separate from the
comparison and restoration obligations.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

namespace Site

variable (a : Site)

def Covers {α : Type} {ok : α → Prop} {guard : Prop} {mass eqns work calls : ℕ}
    (g : Branch.Fragment a.go α ok guard mass eqns work calls) : Prop :=
  ∀ y ∈ g.visits a.f, (a.go y).localCost a.f ≤ g.body.localCost a.f

structure ActiveCharges : Prop where
  direct : ∀ q, Remaining.direct (.affine q) ∈ a.path →
    a.Covers (a.primary.resolve a.rest.active q)
  copy : ∀ z q, Remaining.double z (.affine q) ∈ a.path →
    a.Covers ((a.secondary z).resolve (a.rest.activeCopy z) q)

structure RowCharges : Prop where
  first : ∀ w, Remaining.rows w ∈ a.path → a.Covers (a.early w)
  last : ∀ w, Remaining.direct (.layer (.rows w)) ∈ a.path → a.Covers (a.rest.late w)
  copy : ∀ z w, Remaining.double z (.layer (.rows w)) ∈ a.path → a.Covers (a.rest.lateCopy z w)

structure Charges : Prop where
  rows : a.RowCharges
  active : a.ActiveCharges

end Site

end GI.Quartic.OrdinaryRAM.Regular

