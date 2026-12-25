module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Services

@[expose] public section

/-!
# Ordinary segments between top extensions

The active place stores the size and top estimates for every
consecutive ordinary descendant. At a new anchor, a single
polynomial envelope suffices. A mixed current-top trace provides
the order estimate for the whole return segment.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

namespace Raised

open GI.Faithful.Ordinary.Frame.Stage

namespace Plan

universe i

variable (t : Plan) {hd : 5 ≤ d} {k : ℕ}


structure Place (R : Frame j) where
  job : Internal d
  frame : Frame job
  exact : frame.Exact
  positive : 0 < frame.taskMass
  scope : ∀ {v : Internal d} {G : Frame v} {m : ℕ},
    frame.OrdinaryPath t.a G m → R.Raised G t.domain t.depth

variable {t} (S : t.Services hd k)

def Services.initial (R : Frame j) (he : R.Exact) (hm : 0 < R.taskMass)
    (hy : (packetPower t.a).eval (Scales.mk d).P j.measure ≤
      t.domain.eval (Scales.mk d).P j.measure) : t.Place R where
  job := j
  frame := R
  exact := he
  positive := hm
  scope h := ((h.scope S.models S.estimates).enlarge hy).raised _

def Services.anchor (F : Frame u) (he : F.Exact) (hm : 0 < F.taskMass)
    (hp : R.Raised F p t.depth)
    (hy : ((packetPower t.a).substitute p).eval (Scales.mk d).P j.measure ≤
      t.domain.eval (Scales.mk d).P j.measure) : t.Place R where
  job := u
  frame := F
  exact := he
  positive := hm
  scope h :=
    let hh := hp.after (h.scope S.models S.estimates)
    ⟨hh.measure.trans hy,hh.localOrder,hh.order⟩

def Services.fromTrace (F : Frame u) (he : F.Exact) (hm : 0 < F.taskMass)
    {q : Monomial}
    (hx : CurrentTop.Trace q d j.measure R.taskLabel R.topLog F.taskLabel F.topLog)
    (hn : u.measure ≤ p.eval (Scales.mk d).P j.measure) (hl : F.maxLog ≤ R.maxLog)
    (hz : Raised.index q ≤ t.depth)
    (hy : ((packetPower t.a).substitute p).eval (Scales.mk d).P j.measure ≤
      t.domain.eval (Scales.mk d).P j.measure) : t.Place R :=
  let hh := traced S.models S.estimates hx hn hl
  let ht := Nat.pow_le_pow_right ((by decide : 0 < 2).trans_le (CurrentTop.parameter_min d j.measure)) hz
  S.anchor F he hm ⟨hn,hl,hh.order.trans (Nat.add_le_add_left ht _)⟩ hy

namespace Place

variable (y : t.Place R)

theorem current : R.Raised y.frame t.domain t.depth := y.scope .root

def descend (H : Frame u) (h : y.frame.OrdinaryEdge H t.a) : t.Place R where
  job := u
  frame := H
  exact := h.exact y.exact
  positive := h.positive
  scope g := y.scope ((OrdinaryPath.next .root h).continue g)

def transfer (z : y.frame.Transfer y.exact hd) : t.Place R :=
  y.descend z.frame (z.edge S.order S.models S.estimates)

end Place

end Plan

end Raised

end GI.Faithful.Ordinary.Frame
