module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.RowLast.Events

@[expose] public section

/-!
# Exact decomposition of the initializer trace

The ordinary exit is the only source of a child event. The external
list consists of the two local traces and then the exit trace, in
precisely that order.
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
namespace Visit

variable (v : Visit t)

abbrev finalCall (l : v.x.Ready) :=
  v.x.R.finalCall v.site.go v.x.ord v.x.main v.x.estimates (v.x.s.contains v.x.w)
    v.x.A v.x.B (v.x.s.left_aligned v.x.w) (v.x.s.right_aligned v.x.w)
    v.visit.entry v.visit.scope (v.U.h.late v.a.j).permit v.hd v.send
    v.U.S.tables v.U.S.correct v.U.S.priced v.x.fee l

abbrev after (z : Option v.x.Ready) :=
  v.x.R.afterSettled v.site.go v.x.ord v.x.main v.x.estimates (v.x.s.contains v.x.w)
    v.x.A v.x.B (v.x.s.left_aligned v.x.w) (v.x.s.right_aligned v.x.w)
    v.visit.entry v.visit.scope (v.U.h.late v.a.j).permit v.hd v.send
    v.U.S.tables v.U.S.correct v.U.S.priced v.x.fee z

set_option maxHeartbeats 480000 in
theorem final_eq (l : v.x.Ready) :
    v.view (v.finalCall l) = (v.view (v.restore l (v.x.localValue l))).prepend
      ((v.x.process l).requests v.a.f) := by
  simp only [view,finalCall,RowSource.finalCall,Branch.Fragment.charge,
    Branch.Fragment.afterLocal,Query.run,Query.requests,Events.prepend]
  erw [Query.run_bind,Query.requests_bind]
  rfl

theorem after_eq (z : Option v.x.Ready) :
    v.view (v.after z) = (v.finish (v.x.accepted z)).prepend (v.suffix z) := by
  cases z with
  | none => rfl
  | some l =>
    change v.view (v.finalCall l) = _
    rw [v.final_eq,v.restore_eq]
    rfl

theorem first_body :
    v.initial.body = v.x.settle.bind (fun y => (v.after y).body) := by
  simp only [initial,Late.initial,site,Invocation.site,Invocation.L,Core.dispatch,
    supplier,GI.Faithful.Ordinary.Frame.Quartic.comparison,Branch.Fragment.price,Stage.solveExpanded,RowSource.joinedComparison,
    Branch.Fragment.afterLocal]
  rfl

theorem first_visits :
    v.initial.visits v.site.f = (v.after v.x.settled).visits v.site.f := by
  simp only [initial,Late.initial,site,Invocation.site,Invocation.L,Core.dispatch,
    supplier,GI.Faithful.Ordinary.Frame.Quartic.comparison,Branch.Fragment.price,Stage.solveExpanded,RowSource.joinedComparison,
    Branch.Fragment.afterLocal]
  rfl

theorem same {x y : Events v.site} (h : x.answer = y.answer)
    (hv : x.visits = y.visits) (ha : x.asks = y.asks) : x = y := by
  cases x
  cases y
  simp only [Events.mk.injEq]
  exact ⟨h,hv,ha⟩

theorem first_eq :
    v.view v.initial = (v.view (v.after v.x.settled)).prepend (v.x.settle.requests v.a.f) := by
  apply v.same
  · simp only [view,Events.prepend]
    exact congrArg (QuarticJoined.reply v.x.target)
      ((congrArg (Query.run v.site.f) v.first_body).trans
        (Query.run_bind v.site.f v.x.settle (fun y => (v.after y).body)))
  · simp only [view,Events.prepend]
    exact v.first_visits
  simp only [view,Events.prepend]
  exact (congrArg (Query.requests v.site.f) v.first_body).trans
    (Query.requests_bind v.site.f v.x.settle (fun y => (v.after y).body))

theorem assoc {a : Site} (e : Events a) (s u : List (a.R.Request a.t.rules)) :
    (e.prepend s).prepend u = e.prepend (u ++ s) := by
  simp only [Events.prepend,List.append_assoc]

theorem trace :
    v.view v.initial = (v.finish v.x.arrived).prepend v.issues := by
  rw [v.first_eq,v.after_eq]
  exact assoc _ _ _

end Visit

end GI.Quartic.OrdinaryRAM.Regular.Comparison.Last
