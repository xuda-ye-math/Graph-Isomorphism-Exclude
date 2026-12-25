module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Comparisons.EarlyProof
public import Isomorphism.First.Quartic.Ordinary.Comparisons.LateProof
public import Isomorphism.First.Quartic.Ordinary.Regular.Visible.Arms
public import GIReduce.Abelian.Types.Ordinary.Quartic.Paid

@[expose] public section

/-!
# The early, direct late, and copied late routes

Both late presentations share all program blocks. The short and child
traces of the initial comparison are followed by precisely the exits
that occur in the bilateral restoration.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration

variable {a : Site}

theorem Call.covers (x : Call a) : a.Covers x.branch :=
  Raised.route_pays a.go x.scope x.grant x.G a.hd x.top x.size
    (fun hn => a.y.childPort a.h.paths a.L.X x.G (x.edge hn)) a.f

structure Ready (p : Plan a) (r : Engine) (b : Exit.Engine) (k limit N : ℕ) : Prop where
  localSteps : p.dialogue.Prepared p.start r k a.d N
  initial : p.Initial r k limit N
  exits : ∀ i ∈ p.path, (p.exit i).Prepared b k N

structure Inputs (a : Site) (e t : Engine) (b : Exit.Engine) (k limit N : ℕ) : Prop where
  early : ∀ w, Remaining.rows w ∈ a.path → Ready (Early.plan a w) e b k limit N
  direct : ∀ w, Remaining.direct (.layer (.rows w)) ∈ a.path →
    Ready (Late.direct a w).plan t b k limit N
  copy : ∀ z w, Remaining.double z (.layer (.rows w)) ∈ a.path →
    Ready (Late.copy a z w).plan t b k limit N

variable {e t : Engine} {b : Exit.Engine} {k N : ℕ} {c : Controller}

theorem performs (h : Inputs a e t b k (c.layers.fee N) N) (hN : 1 ≤ N)
    (he : c.arm .early = e.routine k (b.routine k).code)
    (ht : c.arm .late = t.routine k (b.routine k).code)
    (be : (b.routine k).fee N ≤ e.bound N)
    (bt : (b.routine k).fee N ≤ t.bound N) : a.VisibleComparisons k c N := by
  constructor
  · intro w hw
    obtain ⟨l,r,f⟩ := h.early w hw
    exact (Early.represents a w).performs b hN he be l r f
  · intro w hw
    obtain ⟨l,r,f⟩ := h.direct w hw
    exact (Late.direct a w).represents.performs b hN ht bt l r f
  · intro z w hw
    obtain ⟨l,r,f⟩ := h.copy z w hw
    exact (Late.copy a z w).represents.performs b hN ht bt l r f

theorem charges
    (direct : ∀ w, Remaining.direct (.layer (.rows w)) ∈ a.path → (Late.direct a w).plan.Covers)
    (copy : ∀ z w, Remaining.double z (.layer (.rows w)) ∈ a.path →
      (Late.copy a z w).plan.Covers) : a.RowCharges := by
  constructor
  · intro w _
    exact (Early.represents a w).covers (Early.covers a w) (fun _ _ => Call.covers _)
  · intro w hw
    exact (Late.direct a w).represents.covers (direct w hw) (fun _ _ => Call.covers _)
  · intro z w hw
    exact (Late.copy a z w).represents.covers (copy z w hw) (fun _ _ => Call.covers _)

end GI.Quartic.OrdinaryRAM.Regular.Comparison
