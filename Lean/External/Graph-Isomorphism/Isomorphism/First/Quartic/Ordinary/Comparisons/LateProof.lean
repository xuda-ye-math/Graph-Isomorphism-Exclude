module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Comparisons.Late
public import Isomorphism.First.Quartic.Ordinary.Comparisons.Paths
public import Isomorphism.First.Quartic.Ordinary.Comparisons.Charge

@[expose] public section

/-!
# Exact answer, calls and work for the late comparison
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration

namespace Late

variable {a : Site} (x : Late a)


theorem exit_body (q : x.joined.Ticket) :
    (x.exit q).branch.body = (x.branch q).body := by
  simp only [exit,Call.branch,branch,Stage.joined_ticket,Branch.Fragment.price,
    Branch.Fragment.adapt]
  rfl

theorem exit_visits (q : x.joined.Ticket) :
    (x.exit q).branch.visits a.f = (x.branch q).visits a.f := by
  simp only [exit,Call.branch,branch,Stage.joined_ticket,Branch.Fragment.price,
    Branch.Fragment.adapt]
  rfl

theorem body :
    x.fragment.body = x.initial.continueWith (x.joined.answer x.fee) x.branch := by
  simp only [fragment,Stage.joined_fragment,Branch.Fragment.chain,branch]
  rfl

theorem visits :
    x.fragment.visits a.f = x.initial.chainVisits (x.joined.answer x.fee) x.branch a.f := by
  simp only [fragment,Stage.joined_fragment,Branch.Fragment.chain,branch]
  rfl

theorem path :
    x.initial.chainLog (x.joined.answer x.fee) x.branch a.f = x.plan.path := by
  simp only [Branch.Fragment.chainLog,requests,Plan.path,Plan.dialogue,plan,Dialogue.path,
    Dialogue.log,Dialogue.next,first,exit_body]
  rfl

theorem trace_eq : x.plan.visits = fun q => (x.branch q).visits a.f :=
  funext fun q => x.exit_visits q

theorem asks_eq : x.plan.asks = fun q => (x.branch q).body.requests a.f := by
  funext q
  exact congrArg (Query.requests a.f) (x.exit_body q)

theorem debit_eq : x.plan.debit = fun q => (x.branch q).body.localCost a.f := by
  funext q
  exact congrArg (Query.localCost a.f) (x.exit_body q)

set_option maxHeartbeats 700000 in
theorem represents :
    x.plan.Represents (VisibleRows.payload a.j.measure x.stage x.w) x.fragment := by
  constructor
  · rfl
  · erw [body,Branch.Fragment.continueWith_run]
    simp only [result,Plan.answer,Plan.dialogue,plan,Dialogue.result,Dialogue.next,
      first,exit_body,VisibleRows.payload]
    rfl
  · erw [visits,Branch.Fragment.chainVisits,path,trace_eq]
    rfl
  · erw [body,Branch.Fragment.continueWith_requests,path,asks_eq]
    rfl
  · rw [body,debit_eq]
    have h := budget x.initial (x.joined.answer x.fee) x.branch a.f
    rw [path] at h
    exact h

end Late

end GI.Quartic.OrdinaryRAM.Regular.Comparison
