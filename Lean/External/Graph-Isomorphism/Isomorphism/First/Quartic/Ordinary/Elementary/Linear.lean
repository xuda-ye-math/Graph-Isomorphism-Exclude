module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Observe

@[expose] public section

/-!
# The actual principal controller on a visited equation

The visit already implies the interval test. Both internal price
adjustments and the interval fee can be removed from the observable
run, leaving just the stamped linear fragment.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

open GI.Faithful.Ordinary.Elementary
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Frame.Enumeration

namespace Window

variable {a : Site} (x : Window a) (q : x.Question)
    (ha : ¬ q.request.task.topOnly x.F) (h : Live x q)

def principalPorts (e : x.F.Equation a.hd a.k) :=
  LinearSolver.trackedPorts (Mixed.included (.inl a.y) a.L.linear) a.y.reached
    rfl x.exact x.scope e (x.edges e)

variable (v : q.request.task.leaf.frame.V) (hv : q.request.task.leaf.job.origin = some v)

def principalEquation : x.F.Equation a.hd a.k := ⟨q,ha,.linear v hv⟩

def principalBody (e : x.F.Equation a.hd a.k) (hi : e.Inside)
    (y : e.source.request.task.leaf.frame.V) (hy : e.source.request.task.leaf.job.origin = some y) :=
  e.source.request.task.raisedLinearFragment x.F e.source.inside e.live x.exact
    (LinearSolver.support a.t.rates x.u) a.S.tables x.scope (a.h.linear a.j).root a.go
    (x.principalPorts e hi) a.S.correct a.S.priced y hy e.Inside

def principal := x.principalBody (x.principalEquation q ha v hv) h.inside v hv

set_option maxHeartbeats 400000 in
theorem active_linear (e : x.F.Equation a.hd a.k)
    (y : e.source.request.task.leaf.frame.V)
    (hy : e.source.request.task.leaf.job.origin = some y)
    (hs : e.shape = .linear y hy) :
    observe a (x.active e) =
      observe a (e.raisedLinearBody x.exact (LinearSolver.support a.t.rates x.u)
        a.S.tables x.scope (a.h.linear a.j).root a.go (x.principalPorts e)
        a.S.correct a.S.priced y hy) := by
  unfold active equation
  simp only [Equation.raisedShape, hs, Equation.raisedContinuation,
    Equation.raisedLinear, principalPorts]
  erw [observe_price,observe_price,observe_price,observe_charge]

set_option maxHeartbeats 400000 in
theorem active_inside (e : x.F.Equation a.hd a.k) (hi : e.Inside)
    (y : e.source.request.task.leaf.frame.V) (hy : e.source.request.task.leaf.job.origin = some y) :
    observe a (e.raisedLinearBody x.exact (LinearSolver.support a.t.rates x.u)
      a.S.tables x.scope (a.h.linear a.j).root a.go (x.principalPorts e)
      a.S.correct a.S.priced y hy) = observe a (x.principalBody e hi y hy) := by
  unfold Equation.raisedLinearBody principalBody
  erw [dite_eq_left hi]
  rfl

theorem linear_eq :
    x.result q (.active (.linear v hv) ha) = observe a (x.principal q ha h v hv) :=
  let e := x.principalEquation q ha v hv
  (x.active_eq q _ ha).trans ((x.active_linear e v hv rfl).trans
    (x.active_inside e h.inside v hv))

end Window
end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
