module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Window

@[expose] public section

/-!
# The observable effect of an elementary continuation

An internal charge changes neither reply nor log. Capturing the reply
and both ordered lists together also allows the interval test to be
discharged once for all three observations.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

open GI.Faithful.Ordinary.Elementary
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Frame.Enumeration

structure Outcome (a : Site) (α : Type) where
  value : α
  children : List (a.B.Child a.node)
  queries : List (a.R.Request a.t.rules)

variable {a : Site} {α : Type} {ok : α → Prop} {guard : Prop}
    {mass eqns work calls : ℕ}

def observe (a : Site)
    (p : GI.Tasks.Branch.Fragment a.go α ok guard mass eqns work calls) : Outcome a α :=
  ⟨p.body.run a.f,p.visits a.f,p.body.requests a.f⟩

theorem observe_price
    (p : GI.Tasks.Branch.Fragment a.go α ok guard mass eqns work calls)
    {w c : ℕ} (hw : work ≤ w) (hc : calls ≤ c) :
    observe a (p.price hw hc) = observe a p := rfl

theorem observe_charge
    (p : GI.Tasks.Branch.Fragment a.go α ok guard mass eqns work calls) (fee : ℕ) :
    observe a (p.charge fee) = observe a p := rfl

namespace Window

variable (x : Window a) (q : x.Question)

abbrev branch (b : Elementary.Branch q.request.task x.F) :=
  Raised.chooseEquation x.top x.active q b

def result (b : Elementary.Branch q.request.task x.F) : Outcome a b.Reply :=
  observe a (x.branch q b)

theorem top_eq (t : q.request.task.leaf.job.Through (q.request.task.top x.F)) :
    x.result q (.top t) =
      ⟨(x.top.run q t).run a.f,[],(x.top.run q t).requests a.f⟩ := rfl

theorem active_eq (s : q.request.task.leaf.job.Shape) (ha : ¬ q.request.task.topOnly x.F) :
    x.result q (.active s ha) = observe a (x.active ⟨q,ha,s⟩) := rfl

end Window

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
