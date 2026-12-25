module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.RowLast.Sample

@[expose] public section

/-!
# The only possible continuation after the short script

Keep the state word and both ordered event lists together. Branches
that reject either comparison produce the same empty outcome. A
successful branch delegates to the ordinary exit of the common frame.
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

structure Events (a : Site) where
  answer : Bits
  visits : List (a.B.Child a.node)
  asks : List (a.R.Request a.t.rules)

def Events.prepend {a : Site} (e : Events a) (qs : List (a.R.Request a.t.rules)) :
    Events a := { e with asks := qs ++ e.asks }

namespace Visit

variable (v : Visit t)

def view {ok : Answer (v.x.A.Product v.x.B) → Prop} {guard : Prop} {m c w k : ℕ}
    (g : Branch.Fragment v.site.go _ ok guard m c w k) : Events v.site where
  answer := QuarticJoined.reply v.x.target (g.body.run v.site.f)
  visits := g.visits v.site.f
  asks := g.body.requests v.site.f

def finish : Option v.x.Arrival → Events v.site
  | none => ⟨[false],[],[]⟩
  | some q =>
    let g := (v.call q).branch
    ⟨(v.slot q).output (g.body.run v.site.f),g.visits v.site.f,g.body.requests v.site.f⟩

abbrev send : v.y.frame.Sends v.site.B v.site.node t.a :=
  Core.sends v.U.h.paths v.y v.a.X

abbrev restore (l : v.x.Ready) (a : Answer l.packet.C.group) :=
  v.x.R.restoreAccepted v.site.go v.x.ord v.x.main v.x.estimates (v.x.s.contains v.x.w)
    v.x.A v.x.B (v.x.s.left_aligned v.x.w) (v.x.s.right_aligned v.x.w)
    v.visit.entry v.visit.scope (v.U.h.late v.a.j).permit v.hd v.send v.x.fee l a

theorem restore_body (q : v.x.Arrival) :
    (v.restore q.ready (some q.value)).body =
      (((v.call q).branch.body.bind fun y =>
        .charge v.x.fee (.done (v.x.merged q.ready q.value y))).bind fun a =>
          .charge v.x.fee (.done (v.x.restore q.ready a))) := by
  simp only [restore,RowSource.restoreAccepted,RowSource.aligned_call,
    RowSource.meeting,RowSource.meeting_call,Branch.Fragment.finish,
    Branch.Fragment.adapt,Branch.Fragment.price,Call.branch,call,send,Core.sends]
  rfl

theorem restore_visits (q : v.x.Arrival) :
    (v.restore q.ready (some q.value)).visits = (v.call q).branch.visits := by
  simp only [restore,RowSource.restoreAccepted,RowSource.aligned_call,
    RowSource.meeting,RowSource.meeting_call,Branch.Fragment.finish,
    Branch.Fragment.adapt,Branch.Fragment.price,Call.branch,call,send,Core.sends]
  rfl

theorem restore_eq (l : v.x.Ready) (a : Answer l.packet.C.group) :
    v.view (v.restore l a) = v.finish (a.map (fun z => ⟨l,z⟩)) := by
  cases a with
  | none => rfl
  | some z =>
    let q : v.x.Arrival := ⟨l,z⟩
    change v.view (v.restore q.ready (some q.value)) = v.finish (some q)
    simp only [view,v.restore_body,v.restore_visits,Query.run_bind,Query.run,Query.requests_bind,
      Query.requests,List.append_nil,finish]
    rfl

end Visit

end GI.Quartic.OrdinaryRAM.Regular.Comparison.Last
