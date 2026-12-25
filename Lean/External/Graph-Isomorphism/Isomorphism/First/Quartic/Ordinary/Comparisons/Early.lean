module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Comparisons.Plan
public import GIMachine.Quartic.Aligned.Joined.Control

@[expose] public section

/-!
# The focused comparison at the first stage

The comparison phase issues only short questions. Both restoration
calls, including the ones that stop immediately, use the ordinary
exit code of the same mixed ticket.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration

namespace Early

variable (a : Site) (w : GeneratorCoset (a.y.job.cover.group × a.y.job.cover.group))

abbrev stage := a.y.frame.earlyStage a.y.exact

def initial :=
  let K := a.S.kit a.j
  Raised.focused (stage a) w K.order (a.S.scope a.h.paths a.y) K.grant.toBudget
    K.tables K.correct K.priced a.hd

def exit (q : (stage a).Ticket w) : Call a where
  u := a.y.job
  F := a.y.frame
  p := a.t.domain
  scope := a.S.scope a.h.paths a.y
  grant := (a.S.kit a.j).grant
  v := q.job
  G := q.frame
  exact := q.exact_frame
  compact := q.compact
  top := ((stage a).child_controls w q).1
  size := (stage a).child_size w a.S.order q
  edge hn := (Transfer.restore (hd := a.hd) w ⟨q,hn⟩).edge a.S.order a.S.models a.S.estimates

def plan : Plan a where
  Value := GeneratorCoset ((stage a).pairs w)
  Ticket := (stage a).Ticket w
  root := (VisibleRows.payload a.j.measure (stage a) w).input
  state := QuarticJoined.reply (((stage a).left w).pairNumbered ((stage a).right w))
  final z := Rows.reply (stage a) w (((stage a).left w).recover ((stage a).right w) z)
  first := .first
  second := .second
  exit := exit a w
  restore q := q.restore
  start := (initial a w).body.run a.f
  children := []
  external := (initial a w).body.requests a.f
  cost := (initial a w).body.localCost a.f

def branch :=
  Raised.restoration a.go (a.S.scope a.h.paths a.y) (a.S.kit a.j).grant
    (a.S.ports a.h.paths a.y a.L.X) w (a.S.kit a.j).order

abbrev fee := Stage.fee a.y.job a.t.a a.t.rates.operation

end Early

end GI.Quartic.OrdinaryRAM.Regular.Comparison
