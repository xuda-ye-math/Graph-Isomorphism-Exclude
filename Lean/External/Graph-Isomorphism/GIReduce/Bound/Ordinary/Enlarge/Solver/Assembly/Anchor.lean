module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Step.Services

@[expose] public section

/-!
# Ordinary segments in a mixed path

An ordinary segment starts at the root or at a later return from
a preliminary job. The whole segment is priced once at its anchor.
Extending it by a new ordinary edge does not apply a second packet
substitution to the preceding frame.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Bound GI.Tasks GI.Faithful.Inflated

variable {d a k b : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {C c q : Rules} {ht : F.Exact} {hd : 5 ≤ d} {r : Tables.Rates}
    {v w : Monomial}

theorem OrdinaryPath.continue {H : Frame u} {m : ℕ} (h : R.OrdinaryPath a H m)
    {v : Internal d} {G : Frame v} {n : ℕ} (g : H.OrdinaryPath a G n) :
    R.OrdinaryPath a G (m+n) := by
  induction g with
  | root => exact h
  | next _ edge ih => exact .next ih edge

theorem Scope.compose {p y : Monomial} {H : Frame u} (h : R.Scope H p)
    {v : Internal d} {G : Frame v} (g : H.Scope G y) :
    R.Scope G (y.substitute p) where
  measure := by
    rw [Monomial.substitute_eval]
    exact g.measure.trans (y.mono_size _ h.measure)
  top := g.top.trans h.top
  localOrder := g.localOrder.trans h.localOrder

theorem Scope.enlarge {p y : Monomial} (h : R.Scope F p)
    (hsize : p.eval (Scales.mk d).P j.measure ≤ y.eval (Scales.mk d).P j.measure) :
    R.Scope F y := ⟨h.measure.trans hsize,h.top,h.localOrder⟩

namespace Tariff

variable (t : Tariff)

/-- A positive ordinary node. The final field retains the estimate
for later consecutive ordinary descendants, in the original scope. -/
structure Place (R : Frame j) where
  job : Internal d
  frame : Frame job
  exact : frame.Exact
  positive : 0 < frame.taskMass
  scope : ∀ {v : Internal d} {G : Frame v} {m : ℕ},
    frame.OrdinaryPath t.a G m → R.Scope G t.domain

variable {t} (S : t.Services hd k)

def Services.anchor (F : Frame u) (he : F.Exact) (hm : 0 < F.taskMass)
    {p : Monomial} (hp : R.Scope F p)
    (hy : ((packetPower t.a).substitute p).eval (Scales.mk d).P j.measure ≤
      t.domain.eval (Scales.mk d).P j.measure) : t.Place R where
  job := u
  frame := F
  exact := he
  positive := hm
  scope h := (hp.compose (h.scope S.models S.estimates)).enlarge hy

def Services.initial (R : Frame j) (he : R.Exact) (hm : 0 < R.taskMass)
    (hy : (packetPower t.a).eval (Scales.mk d).P j.measure ≤
      t.domain.eval (Scales.mk d).P j.measure) : t.Place R where
  job := j
  frame := R
  exact := he
  positive := hm
  scope h := (h.scope S.models S.estimates).enlarge hy

namespace Place

variable (x : t.Place R)

theorem current : R.Scope x.frame t.domain := x.scope .root

def descend (H : Frame u) (e : x.frame.OrdinaryEdge H t.a) : t.Place R where
  job := u
  frame := H
  exact := e.exact x.exact
  positive := e.positive
  scope h := x.scope ((OrdinaryPath.next .root e).continue h)

def transfer (y : x.frame.Transfer x.exact hd) : t.Place R :=
  x.descend y.frame (y.edge S.order S.models S.estimates)

end Place

end Tariff

end GI.Faithful.Ordinary.Frame
