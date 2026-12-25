module

public import GIReduce.Bound.Ordinary.Nonprincipal.RaisedEquation

@[expose] public section

/-!
# Active equations at a reached ordinary ticket

Both branches use a single family of reached preliminary charts.
All growth, interval and scope proofs are built here. The caller
supplies only the continuation on nonzero linear transport.
-/

open scoped GI.Vector.Affine.Job.Seed.DirectTables

noncomputable section

namespace GI.Faithful.Ordinary.OrbitSolver

open GI.Bound GI.Tables GI.Faithful.Ordinary.Frame

variable {d k e : ℕ} {j u : Internal d} {hd : 5 ≤ d} {p : Monomial}
    {R : Ordinary.Frame j} {F : Ordinary.Frame u}

universe i

variable {t : Raised.Plan} {X : Tariff.Auxiliary.{i}}
    (S : t.Services hd k) (price : Mixed.Budget t e)
    (sparse : Simple.sparseExponent t.a 0 + 2 ≤ e) (grant : Grant t j)
    (y : Mixed.Ticket R e) (go : Mixed.Respond R t e X (.inl y))

abbrev jobs (R : Ordinary.Frame j) (t : Raised.Plan) (e : ℕ) (hd : 5 ≤ d) (k : ℕ) :=
  tracked R (domain t) t.depth e hd k

def localWork (t : Raised.Plan) (j : Internal d) :=
  t.other.prices.work.eval (Scales.mk d).F j.measure

def localCalls (t : Raised.Plan) (j : Internal d) :=
  t.other.prices.calls.eval (Scales.mk d).P j.measure

variable (inc : (jobs R t e hd k).Inclusion X)

def resolve (entry : y.frame.Entry F) (he : F.Exact) (hs : R.Raised F (domain t) t.depth)
    (x : F.Equation hd k) (linear : x.LinearPart go (localWork t j) (localCalls t j)) :
    x.Part go (localWork t j) (localCalls t j) :=
  let P := trackedPorts (Mixed.included (.inl y) inc) S.models S.estimates S.order
    sparse y.reached rfl entry he hs x
  let h := grant.charge hd hs.measure
  x.raisedShape he (localSupport t.rates classifiedExponent u) S.tables S.models.aut
    hs grant.root go S.correct S.priced P h.1 h.2 linear

def active (x : y.frame.Equation hd k)
    (linear : x.LinearPart go (localWork t j) (localCalls t j)) :
    Piece go (localWork t j) (localCalls t j) (Open.active (ht := y.exact) x) :=
  resolve S sparse grant y go inc y.frame.direct_entry y.exact
    ((y.scope S price).after y.frame.selfScope) x linear

def activeCopy (z : GeneratorCoset y.frame.Fiber) (x : (y.frame.originalFrame z).Equation hd k)
    (linear : x.LinearPart go (localWork t j) (localCalls t j)) :
    Piece go (localWork t j) (localCalls t j) (Open.activeCopy (ht := y.exact) z x) :=
  resolve S sparse grant y go inc (y.frame.duplicate_entry z) (y.frame.original_top y.exact z)
    ((y.scope S price).after (y.frame.copyScope z)) x linear

end GI.Faithful.Ordinary.OrbitSolver
