module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.Ordinary.Provenance.Active
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Order
public import Isomorphism.First.Quartic.First.Linear.Jobs.Reach.Trace
public import Isomorphism.First.Quartic.First.Linear.Jobs.Reach.Homogeneous

@[expose] public section

/-!
# Initial auxiliary ports of an ordinary equation

Ordinary equations may request the two linear solvers, including
their preliminary chart requests. Neither solver can use the private
recursive vector or final attachment address at this step.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]


namespace GI.Quartic.OrdinaryRAM.Regular

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Elementary
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Site

structure Initial (a : Site) (extra : a.L.X.Job → Prop) : Prop where
  linear : ∀ z, GI.Faithful.Ordinary.Frame.Enumeration.Prepared.savedProbe a.R a.t a.e a.hd a.k z →
    z.data.equation.source.request.task.leaf.frame.points.Nodup → extra (a.L.linear.place z)
  orbit : ∀ z, extra (a.L.orbit.place z)
  honest : ∀ w, a.B.Good (a.B.next a.node w) ((a.go w).run a.f)

end Site

namespace ElementaryControl.Window

variable {a : Site} (x : Window a) (extra : a.L.X.Job → Prop) (first : a.Initial extra)

include first

theorem principal_initial (e : x.F.Equation a.hd a.k) (hi : e.Inside)
    (v : e.source.request.task.leaf.frame.V)
    (hv : e.source.request.task.leaf.job.origin = some v)
    (ordered : e.source.request.task.leaf.frame.points.Nodup) :
    a.Preserves extra (x.principalBody e hi v hv) := by
  unfold principalBody
  apply Task.linear_seen e.source.request.task x.F e.source.inside e.live x.exact
    (LinearSolver.support a.t.rates x.u) a.S.tables x.scope (a.h.linear a.j).root a.go
    (x.principalPorts e hi) a.S.correct a.S.priced a.f (fun w => Anchor a.R a.e (X := a.L.X) extra (a.B.next a.node w))
  · exact fun _ _ _ => first.linear _ True.intro ordered
  · exact fun _ => first.linear _ True.intro ordered
  · exact fun _ _ _ hb => first.linear _ hb ordered
  · exact first.honest

theorem orbit_initial (e : x.F.Equation a.hd a.k) (hi : e.Inside)
    (w : e.source.request.task.leaf.job.Seed)
    (hn : ¬ GI.Vector.Affine.Principal e.source.request.task.leaf.frame.action
      e.source.request.task.leaf.job.f) :
    a.Preserves extra (x.orbitBody e hi w hn) := by
  unfold Site.Preserves
  rw [orbit_visits_eq]
  exact (x.orbitRoutes e hi w hn).actual_port (a.R.self_bridge a.t.rules) a.go a.f
    (x.orbitDialogue e w hn) (fun w => Anchor a.R a.e (X := a.L.X) extra (a.B.next a.node w)) (fun _ _ => first.orbit _)

omit first in
private theorem tracks_initial {α : Type} {ok : α → Prop} {guard : Prop}
    {mass eqns work calls : ℕ}
    (g : GI.Tasks.Branch.Fragment a.go α ok guard mass eqns work calls)
    {out : Outcome a α} (ho : out = observe a g)
    (h : a.Preserves extra g) :
    a.Aligned extra out.children := by
  rw [ho]
  exact h

theorem initial_result (q : x.Question) (h : Live x q)
    (b : Elementary.Branch q.request.task x.F) :
    a.Aligned extra (x.result q b).children := by
  cases b with
  | top t =>
    rw [top_eq]
    exact fun _ hm => (List.not_mem_nil hm).elim
  | active z ha =>
    cases z with
    | linear v hv =>
      exact tracks_initial extra (x.principal q ha h v hv) (x.linear_eq q ha h v hv)
        (x.principal_initial extra first (x.principalEquation q ha v hv) h.inside v hv h.nodup)
    | perfect w hn =>
      exact tracks_initial extra (x.orbit q ha h w hn) (x.perfect_eq q ha h w hn)
        (x.orbit_initial extra first (x.orbitEquation q ha w hn) h.inside w hn)

theorem initial_preserves (q : x.Question) (h : Live x q) :
    a.Preserves extra (x.fragment q) :=
  x.initial_result extra first q h q.request.branch

end ElementaryControl.Window

end GI.Quartic.OrdinaryRAM.Regular
