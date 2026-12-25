module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Quartic.Ordinary.Provenance.Linear
public import Isomorphism.First.Quartic.Ordinary.Provenance.Orbit
public import Isomorphism.First.Quartic.Ordinary.Provenance.Ports
public import Isomorphism.First.Quartic.Ordinary.Elementary.Linear
public import Isomorphism.First.Quartic.Ordinary.Elementary.OrbitController

@[expose] public section

/-!
# Ordinary equations issue only auxiliary children

The top alternative makes no recursive visit. Every visit of the
principal and perfect alternatives uses an inclusion into the
auxiliary half of the mixed family. The auxiliary half will validate
the layouts of its own ordinary descendants.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Elementary
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Site

def fitted (a : Site) (w : a.B.Child a.node) : Prop :=
  Anchor a.R a.e (X := a.L.X) (fun _ => True) (a.B.next a.node w)

end Site

namespace ElementaryControl.Window

variable {a : Site} (x : Window a)

theorem principal_preserves (e : x.F.Equation a.hd a.k) (hi : e.Inside)
    (v : e.source.request.task.leaf.frame.V)
    (hv : e.source.request.task.leaf.job.origin = some v) :
    a.Preserves (fun _ => True) (x.principalBody e hi v hv) := by
  unfold principalBody
  apply Task.linear_honors e.source.request.task x.F e.source.inside e.live x.exact
    (LinearSolver.support a.t.rates x.u) a.S.tables x.scope (a.h.linear a.j).root a.go
    (x.principalPorts e hi) a.S.correct a.S.priced a.f a.fitted
  · exact fun _ _ _ => True.intro
  · exact fun _ => True.intro
  · exact fun _ _ _ => True.intro

theorem orbit_preserves (e : x.F.Equation a.hd a.k) (hi : e.Inside)
    (w : e.source.request.task.leaf.job.Seed)
    (hn : ¬ GI.Vector.Affine.Principal e.source.request.task.leaf.frame.action
      e.source.request.task.leaf.job.f) :
    a.Preserves (fun _ => True) (x.orbitBody e hi w hn) := by
  unfold Site.Preserves
  rw [orbit_visits_eq]
  exact (x.orbitRoutes e hi w hn).actual_port (a.R.self_bridge a.t.rules) a.go a.f
    (x.orbitDialogue e w hn) a.fitted (fun _ _ => True.intro)

private theorem tracked {α : Type} {ok : α → Prop} {guard : Prop}
    {mass eqns work calls : ℕ}
    (g : GI.Tasks.Branch.Fragment a.go α ok guard mass eqns work calls)
    {out : Outcome a α} (ho : out = observe a g)
    (h : a.Preserves (fun _ => True) g) :
    a.Aligned (fun _ => True) out.children := by
  rw [ho]
  exact h

theorem fitted_result (q : x.Question) (h : Live x q)
    (b : Elementary.Branch q.request.task x.F) :
    a.Aligned (fun _ => True) (x.result q b).children := by
  cases b with
  | top t =>
    rw [top_eq]
    exact fun _ hm => (List.not_mem_nil hm).elim
  | active z ha =>
    cases z with
    | linear v hv =>
      exact tracked (a := a) (x.principal q ha h v hv) (x.linear_eq q ha h v hv)
        (x.principal_preserves (x.principalEquation q ha v hv) h.inside v hv)
    | perfect w hn =>
      exact tracked (a := a) (x.orbit q ha h w hn) (x.perfect_eq q ha h w hn)
        (x.orbit_preserves (x.orbitEquation q ha w hn) h.inside w hn)

theorem preserves (q : x.Question) (h : Live x q) :
    a.Preserves (fun _ => True) (x.fragment q) :=
  x.fitted_result q h q.request.branch

end ElementaryControl.Window

end GI.Quartic.OrdinaryRAM.Regular
