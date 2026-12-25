module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Comparisons.Plan
public import GIMachine.Quartic.Aligned.Joined.Control

@[expose] public section

/-!
# The two late comparisons

The direct and duplicated presentations use one expanded comparison.
Their initial child lists need not be empty. Each later restoration
still names a child of the original ticket.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration

structure Late (a : Site) where
  v : Internal a.d
  F : Frame v
  he : F.Exact
  entry : a.y.frame.Entry F
  scope : a.R.Raised F (Raised.Late.domain a.t) a.t.depth
  w : GeneratorCoset (v.cover.group × v.cover.group)
  edge : ∀ q : ((F.lateStage he).joined w a.S.models a.S.estimates).Ticket,
    ¬ q.frame.Reached a.hd → a.y.frame.OrdinaryEdge q.frame a.t.a

namespace Late

def direct (a : Site) (w : GeneratorCoset (a.y.job.cover.group × a.y.job.cover.group)) :
    Late a where
  v := a.y.job
  F := a.y.frame
  he := a.y.exact
  entry := a.y.frame.direct_entry
  scope := (a.S.scope a.h.paths a.y).after a.y.frame.selfScope
  w := w
  edge q hn := (a.y.frame.lateStage a.y.exact).joined_edge w _ a.S.order a.S.models q
    (q.frame.unfinished_mass a.hd hn)

def copy (a : Site) (z : GeneratorCoset a.y.frame.Fiber)
    (w : GeneratorCoset ((a.y.frame.originalPair z).cover.group ×
      (a.y.frame.originalPair z).cover.group)) : Late a where
  v := a.y.frame.originalPair z
  F := a.y.frame.originalFrame z
  he := a.y.frame.original_top a.y.exact z
  entry := a.y.frame.duplicate_entry z
  scope := (a.S.scope a.h.paths a.y).after (a.y.frame.copyScope z)
  w := w
  edge q hn := a.y.frame.copy_joined_edge z
    ((a.y.frame.originalFrame z).lateStage (a.y.frame.original_top a.y.exact z))
    w _ a.S.order a.S.models q (q.frame.unfinished_mass a.hd hn)

variable {a : Site} (x : Late a)

abbrev stage := x.F.lateStage x.he
abbrev joined := x.stage.joined x.w a.S.models a.S.estimates

def initial := a.L.compare a.y a.go x.F x.he x.entry x.scope x.w

def exit (q : x.joined.Ticket) : Call a where
  u := x.v
  F := x.F
  p := Raised.Late.domain a.t
  scope := x.scope
  grant := (a.h.late a.j).permit
  v := q.job
  G := q.frame
  exact := q.exact_frame
  compact := q.compact
  top := x.stage.joined_top x.w x.joined q
  size := x.stage.joined_size x.w x.joined a.S.order q
  edge := x.edge q

def plan : Plan a where
  Value := GeneratorCoset (x.stage.PairedRows x.w)
  Ticket := x.joined.Ticket
  root := (VisibleRows.payload a.j.measure x.stage x.w).input
  state := QuarticJoined.reply ((x.stage.left x.w).covers (x.stage.right x.w))
  final z := Rows.reply x.stage x.w ((x.stage.left x.w).returnPairs (x.stage.right x.w) z)
  first := .first
  second := .second
  exit := x.exit
  restore q := q.restore
  start := x.initial.body.run a.f
  children := x.initial.visits a.f
  external := x.initial.body.requests a.f
  cost := x.initial.body.localCost a.f

def ports : x.stage.JoinedPorts x.w x.joined a.hd a.B a.node :=
  fun q hn => a.y.childPort a.h.paths a.L.X q.frame (x.edge q hn)

def branch := x.stage.joined_ticket a.go x.w x.joined a.hd a.S.order a.S.models x.scope
  (a.h.late a.j).permit x.ports

abbrev fee := a.t.fee.eval (Scales.mk a.d).F x.v.measure

def fragment := x.stage.joined_fragment a.go x.w x.joined a.hd a.S.order a.S.models x.scope
  (a.h.late a.j).permit x.ports x.initial x.fee

end Late

end GI.Quartic.OrdinaryRAM.Regular.Comparison
