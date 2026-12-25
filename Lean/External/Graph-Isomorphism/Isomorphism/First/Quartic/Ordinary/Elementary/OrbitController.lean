module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Orbit
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect

@[expose] public section

/-!
# A single evaluation of the actual orbit dialogue suffices

Only the ordinary and preliminary ticket words occur in the inner
schedule. The raised trace theorem ensures every preliminary ticket has
a physical child port, independently of the supplied external answers.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

open GI.Faithful.Ordinary.Elementary
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Frame.Enumeration

open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

section

open GI.Bound GI.Faithful.Layer GI.Vector.Affine GI.Abelian.Types

universe n i

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j) (w : q.leaf.job.Seed)
    (hn : ¬ Principal q.leaf.frame.action q.leaf.job.f) (ha : ¬ q.topOnly F)
    (hu : U.group ≤ F.kernel) (he : F.Exact) {c : Rules} {r : Tables.Rates} {a : ℕ}
    (H : OrbitSolver.Support c r a j) (T : Tables.Reduction r d)
    (h : Simple.ExceptionalAut.{0} d a)
    {u : Internal d} {R : Ordinary.Frame u} {p : Monomial} {e : ℕ} {C : Rules}
    (scope : R.Raised F p e) (permit : RulesWithin u (Raised.TopService.budget c p e) C)
    {𝔅 : GI.Tasks.Branch.{n,i,0}} {x : 𝔅.Node}
    (go : 𝔅.Calls (fun z : R.Request C => z.val.Reply) x)
    (A : q.OrbitPorts F w hn 𝔅 x) (ht : T.Correct) (hp : T.Priced)
    (f : R.ShortAnswers C)

private theorem route_visits (guard : Prop) :
    (q.orbitRaisedFragment F w hn ha hu he H T h scope permit go A ht hp guard).visits f =
      (q.orbitRoutes F w hn A).actual (R.self_bridge C) go f
        (q.orbitRaised F w hn ha hu he H T h scope permit) := by
  dsimp only [Task.orbitRaisedFragment]

end

namespace Window

variable {a : Site} (x : Window a) (e : x.F.Equation a.hd a.k) (hi : e.Inside)
    (y : e.source.request.task.leaf.job.Seed)
    (hy : ¬ GI.Vector.Affine.Principal e.source.request.task.leaf.frame.action
      e.source.request.task.leaf.job.f)

def orbitRoutes :=
  e.source.request.task.orbitRoutes x.F y hy (x.orbitPorts e y hy hi)

def orbitDialogue :=
  e.source.request.task.orbitRaised x.F y hy e.live e.source.inside x.exact
    (OrbitSolver.localSupport a.t.rates OrbitSolver.classifiedExponent x.u)
    a.S.tables a.S.models.aut x.scope (a.h.orbit a.j).root

abbrev orbitAnswers :=
  (x.orbitRoutes e hi y hy).answer (a.R.self_bridge a.t.rules) a.go a.f

abbrev orbitPath := (x.orbitDialogue e y hy).requests (x.orbitAnswers e hi y hy)

theorem orbit_allowed :
    ∀ t ∈ x.orbitPath e hi y hy, (x.orbitRoutes e hi y hy).allowed t :=
  e.source.request.task.raisedRoutes_allowed x.F y hy e.live e.source.inside x.exact
    (OrbitSolver.localSupport a.t.rates OrbitSolver.classifiedExponent x.u)
    a.S.tables a.S.models.aut x.scope (a.h.orbit a.j).root
    (x.orbitPorts e y hy hi) (x.orbitAnswers e hi y hy)

variable (W : Wire a.B (fun q : a.R.Request a.t.rules => q.val.Reply))
    (m : ℕ) (r : Block) (input : Bits) (reply : e.Reply → Bits) (limit charge : ℕ)

def OrbitProgram : Prop :=
  let D := x.orbitRoutes e hi y hy
  let L := a.R.self_bridge a.t.rules
  let h := x.orbitAnswers e hi y hy
  ∀ w : Bits, w.length ≤ limit →
    ∃ n, Eval (schedule m a.d (Orbit.incoming D L W) (Orbit.outgoing D L a.P a.f W))
      r (held input w) (held (reply ((x.orbitDialogue e y hy).run h)) w)
      (x.orbitPath e hi y hy) n ∧ n ≤ charge

theorem orbit_body_eq :
    (x.orbitBody e hi y hy).body =
      (x.orbitDialogue e y hy).substitute
        ((x.orbitRoutes e hi y hy).send (a.R.self_bridge a.t.rules) a.go) := rfl

theorem orbit_visits_eq :
    (x.orbitBody e hi y hy).visits a.f =
      (x.orbitRoutes e hi y hy).actual (a.R.self_bridge a.t.rules) a.go a.f
        (x.orbitDialogue e y hy) := by
  exact route_visits e.source.request.task x.F y hy e.live e.source.inside x.exact
    (OrbitSolver.localSupport a.t.rates OrbitSolver.classifiedExponent x.u)
    a.S.tables a.S.models.aut x.scope (a.h.orbit a.j).root a.go
    (x.orbitPorts e y hy hi) a.S.correct a.S.priced a.f e.Inside

theorem orbit_run (hr : x.OrbitProgram e hi y hy W m r input reply limit charge) :
    let g := x.orbitBody e hi y hy
    Run W a.P a.f a.node m a.d r input (reply (g.body.run a.f))
      (g.visits a.f) (g.body.requests a.f) limit charge := by
  dsimp only
  erw [orbit_body_eq,orbit_visits_eq]
  exact Orbit.compile (x.orbitRoutes e hi y hy) (a.R.self_bridge a.t.rules)
    a.P a.f W (x.orbitDialogue e y hy) (reply := reply) (x.orbit_allowed e hi y hy) hr

end Window
end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
