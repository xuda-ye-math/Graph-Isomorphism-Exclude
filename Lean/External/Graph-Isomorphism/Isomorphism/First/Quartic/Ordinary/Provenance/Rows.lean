module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Provenance.Ports
public import Isomorphism.First.Quartic.Ordinary.Provenance.Joined
public import Isomorphism.First.Quartic.Ordinary.Comparisons.Combine

@[expose] public section

/-!
# Pointwise kernel lifts at all row exits

A row trace is the initial comparison followed by the actual
restoration dialogue. Every restoration uses the numbered frame of
its ticket. The late initializer can also run a common meeting,
whose port was checked separately.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration

namespace Regular

namespace Site

structure RowLifts (a : Site) (extra : a.L.X.Job → Prop) : Prop where
  first : ∀ w, a.Preserves extra (a.early w)
  last : ∀ w, a.Preserves extra (a.rest.late w)
  copy : ∀ z w, a.Preserves extra (a.rest.lateCopy z w)

end Site

namespace Comparison

variable {a : Site} {extra : a.L.X.Job → Prop}
    {α : Type} {ok : α → Prop} {guard : Prop} {mass eqns work calls : ℕ}
    {z : Payload α} {g : Branch.Fragment a.go α ok guard mass eqns work calls}
    {p : Plan a}

theorem Plan.Represents.preserves (h : p.Represents z g)
    (start : a.Aligned extra p.children) (all : ∀ i, FrameTable.Pointwise (p.exit i).G) :
    a.Preserves extra g := by
  unfold Site.Preserves
  rw [h.trace]
  intro y hy
  rcases List.mem_append.mp hy with h₁ | h₂
  · exact start y h₁
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h₂
  exact (p.exit i).preserves extra (all i) y hi

theorem Early.preserves (a : Site) (extra : a.L.X.Job → Prop)
    (w : GeneratorCoset (a.y.job.cover.group × a.y.job.cover.group)) :
    a.Preserves extra (a.early w) :=
  (Early.represents a w).preserves (fun _ h => (List.not_mem_nil h).elim)
    (fun q => Linked.Presented.Side.Ticket.pointwise q)

theorem Late.preserves (x : Late a) (start : a.Aligned extra x.plan.children) :
    a.Preserves extra x.fragment :=
  x.represents.preserves start (fun q => Linked.Presented.Side.Join.Ticket.pointwise q)

set_option maxHeartbeats 700000 in
theorem row_lifts (a : Site) (extra : a.L.X.Job → Prop)
    (init : ∀ x : Late a, a.Aligned extra x.plan.children) :
    a.RowLifts extra where
  first := Early.preserves a extra
  last w := (Late.direct a w).preserves (init (Late.direct a w))
  copy z w := (Late.copy a z w).preserves (init (Late.copy a z w))

end Comparison

end Regular

namespace Invocation

open Regular.Comparison

variable {d e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    (a : Invocation U) (y : Mixed.Ticket a.R e) (extra : a.X.Job → Prop)

private theorem ports_preserve {j : Internal d} {R : Frame j} {X : Tariff.Auxiliary}
    (price : Mixed.Budget t e) (u : Mixed.Ticket R e) (p : X.Job → Prop) :
    Sends.Preserves (Core.sends price u X)
      (fun w => Anchor R e (X := X) p ((Mixed.family R e X).next (.inl u) w)) := by
  intro v G h hp
  exact hp

set_option maxHeartbeats 450000 in
theorem late_aligned (x : Late (a.site y)) :
    (a.site y).Aligned extra x.plan.children := by
  let I := fun w : (a.site y).B.Child (a.site y).node =>
    a.anchored extra ((a.site y).B.next (a.site y).node w)
  have valid : Sends.Preserves (Core.sends U.h.paths y a.X) I :=
    ports_preserve (X := a.X) U.h.paths y extra
  change x.initial.Honors a.f I
  exact GI.Faithful.Ordinary.Frame.Quartic.comparison_honors (a.site y).go U.S (U.h.late a.j) (Core.sends U.h.paths y a.X)
    x.he x.entry x.scope x.w a.f valid

theorem row_lifts : (a.site y).RowLifts extra :=
  Regular.Comparison.row_lifts (a.site y) extra (a.late_aligned y extra)

end Invocation

end GI.Quartic.OrdinaryRAM
