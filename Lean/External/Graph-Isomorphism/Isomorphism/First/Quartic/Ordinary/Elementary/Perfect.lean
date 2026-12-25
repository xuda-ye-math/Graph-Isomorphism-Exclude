module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Observe

@[expose] public section

/-!
# The orbit continuation on a visited perfect seed

The active perfect section is retained exactly. The proof of interval
membership selects the nontrivial branch of the internal test, so the
reply, children and external requests are precisely those of the orbit
dialogue with its actual mixed ports.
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

def orbitPorts (e : x.F.Equation a.hd a.k) :=
  OrbitSolver.trackedPorts (Mixed.included (.inl a.y) a.L.orbit)
    a.S.models a.S.estimates a.S.order a.h.sparse a.y.reached rfl x.entry x.exact x.scope e

variable (w : q.request.task.leaf.job.Seed)
    (hn : ¬ GI.Vector.Affine.Principal q.request.task.leaf.frame.action q.request.task.leaf.job.f)

def orbitEquation : x.F.Equation a.hd a.k := ⟨q,ha,.perfect w hn⟩

def orbitBody (e : x.F.Equation a.hd a.k) (hi : e.Inside)
    (y : e.source.request.task.leaf.job.Seed)
    (hy : ¬ GI.Vector.Affine.Principal e.source.request.task.leaf.frame.action
      e.source.request.task.leaf.job.f) :=
  e.source.request.task.orbitRaisedFragment x.F y hy e.live e.source.inside x.exact
    (OrbitSolver.localSupport a.t.rates OrbitSolver.classifiedExponent x.u)
    a.S.tables a.S.models.aut x.scope (a.h.orbit a.j).root a.go
    (x.orbitPorts e y hy hi) a.S.correct a.S.priced e.Inside

def orbit := x.orbitBody (x.orbitEquation q ha w hn) h.inside w hn

private theorem price_seed {j : Internal a.d} {k l : ℕ} {F : Frame j}
    {c : Rules} {r : Tables.Rates} {p : Bound.Monomial} {d : ℕ}
    (e : F.Equation a.hd k) (y : e.source.request.task.leaf.job.Seed)
    (hy : ¬ GI.Vector.Affine.Principal e.source.request.task.leaf.frame.action
      e.source.request.task.leaf.job.f) (he : F.Exact)
    (H : OrbitSolver.Support c r l j) (T : Tables.Reduction r a.d)
    (aut : Simple.ExceptionalAut.{0} a.d l) (scope : a.R.Raised F p d)
    (permit : RulesWithin a.j (Raised.TopService.budget c p d) a.t.rules)
    (A : e.SeedPorts y hy a.B a.node) (ht : T.Correct) (hp : T.Priced) :
    observe a (e.raisedSeed y hy he H T aut scope permit a.go A ht hp) =
      observe a (e.raisedBody y hy he H T aut scope permit a.go A ht hp) := by
  unfold Equation.raisedSeed
  exact (observe_price (a := a) _ _ _).trans (observe_charge (a := a) _ _)

theorem forget_seed (e : x.F.Equation a.hd a.k)
    (y : e.source.request.task.leaf.job.Seed)
    (hy : ¬ GI.Vector.Affine.Principal e.source.request.task.leaf.frame.action
      e.source.request.task.leaf.job.f) :
    observe a (e.raisedSeed y hy x.exact
      (OrbitSolver.localSupport a.t.rates OrbitSolver.classifiedExponent x.u)
      a.S.tables a.S.models.aut x.scope (a.h.orbit a.j).root a.go
      (x.orbitPorts e y hy) a.S.correct a.S.priced) =
    observe a (e.raisedBody y hy x.exact
      (OrbitSolver.localSupport a.t.rates OrbitSolver.classifiedExponent x.u)
      a.S.tables a.S.models.aut x.scope (a.h.orbit a.j).root a.go
      (x.orbitPorts e y hy) a.S.correct a.S.priced) := by
  exact price_seed e y hy x.exact _ _ _ x.scope _ _ a.S.correct a.S.priced

theorem active_perfect :
    let e := x.orbitEquation q ha w hn
    observe a (x.active e) =
    observe a (e.raisedBody w hn x.exact
      (OrbitSolver.localSupport a.t.rates OrbitSolver.classifiedExponent x.u)
      a.S.tables a.S.models.aut x.scope (a.h.orbit a.j).root a.go
      (x.orbitPorts e w hn) a.S.correct a.S.priced) := by
  let e := x.orbitEquation q ha w hn
  let z := e.raisedSeed w hn x.exact
    (OrbitSolver.localSupport a.t.rates OrbitSolver.classifiedExponent x.u)
    a.S.tables a.S.models.aut x.scope (a.h.orbit a.j).root a.go
    (x.orbitPorts e w hn) a.S.correct a.S.priced
  have ho := (a.h.orbit a.j).charge a.hd x.scope.measure
  have h₁ := observe_price (a := a) (z.price ho.1 ho.2)
    (previous_work a.hd a.t.other a.j) le_rfl
  exact h₁.trans ((observe_price (a := a) z ho.1 ho.2).trans (x.forget_seed e w hn))

set_option maxHeartbeats 400000 in
theorem orbit_inside (e : x.F.Equation a.hd a.k) (hi : e.Inside)
    (y : e.source.request.task.leaf.job.Seed)
    (hy : ¬ GI.Vector.Affine.Principal e.source.request.task.leaf.frame.action
      e.source.request.task.leaf.job.f) :
    observe a (e.raisedBody y hy x.exact
      (OrbitSolver.localSupport a.t.rates OrbitSolver.classifiedExponent x.u)
      a.S.tables a.S.models.aut x.scope (a.h.orbit a.j).root a.go
      (x.orbitPorts e y hy) a.S.correct a.S.priced) = observe a (x.orbitBody e hi y hy) := by
  unfold Equation.raisedBody orbitBody
  erw [dite_eq_left hi]
  rfl

theorem perfect_eq :
    x.result q (.active (.perfect w hn) ha) = observe a (x.orbit q ha h w hn) :=
  let e := x.orbitEquation q ha w hn
  (x.active_eq q _ ha).trans ((x.active_perfect q ha w hn).trans
    (x.orbit_inside e h.inside w hn))

end Window
end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
