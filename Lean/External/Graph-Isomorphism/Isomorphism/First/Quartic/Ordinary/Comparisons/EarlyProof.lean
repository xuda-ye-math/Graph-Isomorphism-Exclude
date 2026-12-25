module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Comparisons.Early
public import Isomorphism.First.Quartic.Ordinary.Comparisons.Paths
public import Isomorphism.First.Quartic.Ordinary.Comparisons.Charge

@[expose] public section

/-!
# Exact answer, calls and work for the early comparison
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration

namespace Early

variable (a : Site) (w : GeneratorCoset (a.y.job.cover.group × a.y.job.cover.group))


theorem exit_body (q : (stage a).Ticket w) :
    (exit a w q).branch.body = (branch a w q).body := by
  simp only [exit,Call.branch,branch,Raised.restoration,Branch.Fragment.price,Core.ports]
  rfl

theorem exit_visits (q : (stage a).Ticket w) :
    (exit a w q).branch.visits a.f = (branch a w q).visits a.f := by
  simp only [exit,Call.branch,branch,Raised.restoration,Branch.Fragment.price,Core.ports]
  rfl

theorem body :
    (a.early w).body = (initial a w).program (branch a w) (fee a) := by
  simp only [Site.early,Raised.early,Raised.Comparison.fragment,initial,branch,stage,fee]

theorem visits :
    (a.early w).visits a.f =
      (initial a w).visits (branch a w) (fee a) a.f := by
  simp only [Site.early,Raised.early,Raised.Comparison.fragment,initial,branch,stage,fee]

theorem path :
    (initial a w).log (branch a w) (fee a) a.f = (plan a w).path := by
  simp only [Raised.Comparison.log,Raised.Comparison.attempt,requests,Plan.path,
    Plan.dialogue,plan,Dialogue.path,Dialogue.log,Dialogue.next,first,exit_body]

  rfl

theorem trace_eq : (plan a w).visits = fun q => (branch a w q).visits a.f :=
  funext fun q => exit_visits a w q

theorem asks_eq : (plan a w).asks = fun q => (branch a w q).body.requests a.f := by
  funext q
  exact congrArg (Query.requests a.f) (exit_body a w q)

theorem debit_eq : (plan a w).debit = fun q => (branch a w q).body.localCost a.f := by
  funext q
  exact congrArg (Query.localCost a.f) (exit_body a w q)

set_option maxHeartbeats 700000 in
theorem represents :
    (plan a w).Represents (VisibleRows.payload a.j.measure (stage a) w) (a.early w) := by
  constructor
  · rfl
  · erw [body,Raised.Comparison.run]
    simp only [Raised.Comparison.attempt,result,Plan.answer,Plan.dialogue,plan,
      Dialogue.result,Dialogue.next,first,exit_body,VisibleRows.payload]
    rfl
  · erw [visits,Raised.Comparison.visits,path,trace_eq]
    have h : (plan a w).children = [] := rfl
    rw [h,List.nil_append]
    rfl
  · erw [body,Raised.Comparison.requests,path,asks_eq]
    rfl
  · rw [body,debit_eq]
    have h := budget (initial a w) (branch a w) (fee a) a.f
    rw [path] at h
    exact h

theorem covers : (plan a w).Covers := by
  intro _ h
  exact False.elim (List.not_mem_nil h)

end Early

end GI.Quartic.OrdinaryRAM.Regular.Comparison
