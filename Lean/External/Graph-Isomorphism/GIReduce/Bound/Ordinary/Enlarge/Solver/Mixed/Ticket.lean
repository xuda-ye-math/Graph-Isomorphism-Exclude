module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Budget

@[expose] public section

/-!
# Ordinary jobs reached in a mixed execution

The initial positive job is admitted without a compression
hypothesis. Positive returns from auxiliary nodes and direct
ordinary descendants are compressed. The scope is derived
uniformly from the history of actual domain operations.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Bound GI.Tasks GI.Height GI.Faithful.Linked

variable {d a e : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {r : Tables.Rates} {c : Rules}

namespace Mixed

structure Ticket (R : Frame j) (e : ℕ) where
  job : Internal d
  frame : Frame job
  exact : frame.Exact
  positive : 0 < frame.taskMass
  compact : job.measure ≤ j.measure ∨ job.Compact
  reached : Reached R e (ordinary frame)

namespace Ticket

variable {t : Raised.Plan} {hd : 5 ≤ d} {k : ℕ}

def initial (R : Frame j) (he : R.Exact) (hm : 0 < R.taskMass) : Ticket R e :=
  ⟨j,R,he,hm,.inl le_rfl,.start⟩

def resume {x : State} (h : Reached R e x) (F : Frame u) (he : F.Exact)
    (hm : 0 < F.taskMass) (hc : u.Compact)
    (s : Edge d (factor d e) x (ordinary F)) : Ticket R e :=
  ⟨u,F,he,hm,.inr hc,.extend h s⟩

variable (y : Ticket R e) (S : t.Services hd k) (price : Budget t e)

include S price in
theorem scope : R.Raised y.frame t.domain t.depth :=
  Reached.raised S.models S.estimates price y.reached y.compact

def descend (F : Frame u) (h : y.frame.OrdinaryEdge F t.a) : Ticket R e :=
  resume y.reached F (h.exact y.exact) h.positive h.compact
    (.ordinary_step h (sparse_le d price.sparse))

def transfer (z : y.frame.Transfer y.exact hd) : Ticket R e :=
  y.descend price z.frame (z.edge S.order S.models S.estimates)

def place : t.Place R where
  job := y.job
  frame := y.frame
  exact := y.exact
  positive := y.positive
  scope h := by
    apply Reached.raised S.models S.estimates price
      (y.reached.ordinary h (sparse_le d price.sparse))
    cases h with
    | root => exact y.compact
    | next _ s => exact Or.inr s.compact

end Ticket

end Mixed

end GI.Faithful.Ordinary.Frame
