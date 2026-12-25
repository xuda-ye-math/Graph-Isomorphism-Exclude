module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Cost.Envelope

@[expose] public section

/-!
# Resources available at an actual equation

These bounds refer to the root credit and the selected branch of a
live equation. The chart allowances follow from the two existing
monomial estimates after substituting the bound for a copied frame.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open Regular Regular.ElementaryControl Regular.Comparison
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Regular.ElementaryControl.Cost

open GI.Quartic.Large.Linear
open Regular.Layers

structure Resources (a : Site) (layer : Routine) (N : ℕ) : Prop where
  cap : Comparison.Capacity a.d N
  param : (Scales.mk a.d).P ≤ N
  measure : a.j.measure ≤ N
  valid : ∀ z : a.R.Request a.t.rules, z.val.Good (a.f z)
  count : events a ≤ capacity a.t N
  ordinary : ∀ z, (a.visible.answer z (a.f z)).length ≤ Initial.response a.t N
  input : ∀ {x : Window a} {q : x.Question}, Live x q →
    ∀ {b : Elementary.Branch q.request.task x.F}, q.request.branch = b →
      (body a.j.measure q b).length ≤ Initial.incoming a.t layer N

namespace Resources

variable {a : Site} {layer : Routine} {N : ℕ} (h : Resources a layer N)
include h

theorem inside (x : Window a) (p : GI.Bound.Monomial) :
    p.eval (Scales.mk a.d).P x.u.measure ≤ span a.t p N := by
  have hb := Initial.power_le (p.substitute (OrbitSolver.domain a.t)) a.j h.param h.measure
  rw [GI.Bound.Monomial.substitute_eval] at hb
  exact (p.monotone le_rfl x.scope.measure).trans hb

theorem linear (x : Window a) (q : x.Question) (ha : ¬q.request.task.topOnly x.F) :
    (q.request.task.linearCounts x.F q.inside ha).width ≤ width a.t N :=
  ((q.request.task.linear_count_bound x.F q.inside ha).trans
    (h.inside x Elementary.Available.extent)).trans (Nat.le_add_right _ _)

theorem perfect (x : Window a) (q : x.Question) (w : q.request.task.leaf.job.Seed)
    (hn : ¬GI.Vector.Affine.Principal q.request.task.leaf.frame.action q.request.task.leaf.job.f) :
    (q.request.task.orbitCounts x.F w).width ≤ width a.t N :=
  ((q.request.task.orbitCount_width x.F w hn a.S.models.aut).trans
    (h.inside x (OrbitSolver.extent OrbitSolver.classifiedExponent))).trans (Nat.le_add_left _ _)

end Resources

end Regular.ElementaryControl.Cost

namespace Invocation

variable {d e k N m : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    (a : Invocation U) (y : Mixed.Ticket a.R e) (hN : a.credit ≤ N)
    (hy : a.visited y)

include hN hy

theorem activeResources {c : Controller}
    (layers : (a.site y).VisibleLayers m visibleFormat c N) :
    Cost.Resources (a.site y) c.layers N where
  cap := a.rowCapacity hN
  param := a.param_bound hN
  measure := a.measure_bound hN
  valid := a.hf
  count := a.activeEvents y hN hy
  ordinary := a.comparisonReply y hN
  input h _ hb := h.body_bound layers a.hf (a.measure_bound hN) (a.ticket_bound y hN) hb

end Invocation

end GI.Quartic.OrdinaryRAM
