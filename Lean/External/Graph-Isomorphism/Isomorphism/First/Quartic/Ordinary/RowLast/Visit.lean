module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.RowLast.Interface
public import Isomorphism.First.Quartic.Ordinary.RowMeet.Visible

@[expose] public section

/-!
# Interpreting a late visit on its actual control site

A fixed degree and installation determine the table port. The late
stage supplies its row instance and the enclosing ordinary frame. An
arrival is not assumed to be genuine when constructing the meeting
call. Both the direct case and the duplicated case use these definitions.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison.Last

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Faithful.Linked
open GI.Quartic.Large.Replay (record)
open RowFocus GI.Tasks

variable {t : Raised.Plan}

structure Visit (t : Raised.Plan) where
  d : ℕ
  hd : 5 ≤ d
  e : ℕ
  k : ℕ
  U : Installation t e hd k
  a : Invocation U
  y : Mixed.Ticket a.R e
  visit : Late (a.site y)
  positive : 0 < visit.F.m
  pointwise : FrameTable.Pointwise visit.F

namespace Visit

variable (v : Visit t)

abbrev site := v.a.site v.y
abbrev plan := v.visit.plan
abbrev initial := v.visit.initial
abbrev port : Port t.rates :=
  ⟨v.d,v.a.j,v.a.R,t.rules,v.U.S.tables,v.site.f,Codec.nat.put v.a.j.measure⟩

abbrev x : RowTrial.Case t.rates where
  port := v.port
  a := t.a
  e := t.depth
  p := Raised.Late.domain t
  job := v.visit.v
  frame := v.visit.F
  ord := v.U.S.order
  scope := v.visit.scope
  budget := (v.U.h.late v.a.j).permit.toBudget
  hd := v.hd
  he := v.visit.he
  w := v.visit.w
  measure := v.a.j.measure
  main := v.U.S.models
  estimates := v.U.S.estimates
  fee := v.visit.fee

abbrev slot (q : v.x.Arrival) : RowTrial.Slot t.rates :=
  ⟨v.x,q,v.positive,v.pointwise⟩

def call (q : v.x.Arrival) : Call v.site where
  u := v.visit.v
  F := v.visit.F
  p := Raised.Late.domain t
  scope := v.visit.scope
  grant := (v.U.h.late v.a.j).permit
  v := v.x.ticket q.ready q.value
  G := v.x.visit q.ready q.value
  exact := (v.x.cuts q.ready).frame_exact q.value q.ready.second
  compact := (v.x.cuts q.ready).request_compact q.value q.ready.second
  top := v.x.R.meeting_top q.ready.packet.C (v.x.cuts q.ready) q.value q.ready.second
  size := v.x.R.meeting_size q.ready.packet.C (v.x.cuts q.ready) q.value q.ready.second v.x.ord
  edge hn := v.x.R.meeting_edge q.ready.packet.C (v.x.cuts q.ready) q.value q.ready.second
    v.x.ord v.x.main (v.x.s.contains v.x.w)
    (v.x.R.common_cheap v.x.main v.x.estimates (v.x.s.contains v.x.w)
      v.x.B (v.x.s.right_aligned v.x.w) q.ready.packet.C q.ready.packet.right)
    v.visit.entry ((v.x.visit q.ready q.value).unfinished_mass v.hd hn)

theorem root : v.plan.root = v.x.row.visible := rfl

end Visit

end GI.Quartic.OrdinaryRAM.Regular.Comparison.Last

