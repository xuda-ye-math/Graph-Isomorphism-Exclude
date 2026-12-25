module

public import GIReduce.Abelian.Types.Ordinary.Tracked
public import GIReduce.Abelian.Types.Ordinary.Rates
public import GIReduce.Bound.Ordinary.Nonprincipal.Active

@[expose] public section

/-!
# Both active cases for a reached mixed ticket

The orbit and linear branches now use their actual recursive
addresses. No solver for a pending linear equation is assumed.
The remaining handlers belong to the resulting V and R jobs.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.LinearSolver

open GI.Bound GI.Tasks GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Elementary
open GI.Abelian.Preliminary GI.Vector.Affine
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k e : ℕ} {j u : Internal d} {hd : 5 ≤ d} {p : Monomial}
    {R : Ordinary.Frame j} {F : Ordinary.Frame u}
    {v : Internal d} {P : Ordinary.Frame v} {a b : ℕ}

universe i

variable {t : Raised.Plan} {X : Tariff.Auxiliary.{i}}
    (S : t.Services hd k) (price : Mixed.Budget t e)
    (grant : Grant t j) (y : Mixed.Ticket R e) (go : Mixed.Respond R t e X (.inl y))

abbrev jobs (R : Ordinary.Frame j) (t : Raised.Plan) (e : ℕ) (hd : 5 ≤ d) (k : ℕ) :=
  tracked R (OrbitSolver.domain t) t.depth e hd k

variable (inc : (jobs R t e hd k).Inclusion X)

def linear (he : F.Exact) (scope : R.Raised F (OrbitSolver.domain t) t.depth)
    (x : F.Equation hd k) (h : x.Inside → Edges (b := e) (P := y.frame) x) :
    x.LinearPart go (OrbitSolver.localWork t j) (OrbitSolver.localCalls t j) :=
  let P := trackedPorts (Mixed.included (.inl y) inc) y.reached rfl he scope x h
  let bound := grant.charge hd scope.measure
  x.raisedContinuation he (support t.rates u) S.tables scope grant.root go
    P S.correct S.priced bound.1 bound.2

variable (sparse : Simple.sparseExponent t.a 0 + 2 ≤ e)
    (orbit : OrbitSolver.Grant t j) (seed : (OrbitSolver.jobs R t e hd k).Inclusion X)

def active (x : y.frame.Equation hd k) :
    Piece go (OrbitSolver.localWork t j) (OrbitSolver.localCalls t j)
      (Open.active (ht := y.exact) x) :=
  OrbitSolver.active S price sparse orbit y go seed x
    (linear S grant y go inc y.exact ((y.scope S price).after y.frame.selfScope) x
      (fun hx => x.linear_edges hx S.models S.estimates y.exact))

def activeCopy (z : GeneratorCoset y.frame.Fiber) (x : (y.frame.originalFrame z).Equation hd k) :
    Piece go (OrbitSolver.localWork t j) (OrbitSolver.localCalls t j)
      (Open.activeCopy (ht := y.exact) z x) :=
  OrbitSolver.activeCopy S price sparse orbit y go seed z x
    (linear S grant y go inc (y.frame.original_top y.exact z)
      ((y.scope S price).after (y.frame.copyScope z)) x
      (Equation.linear_copy_edges S.models S.estimates y.exact z x))

end GI.Faithful.Ordinary.Elementary.LinearSolver
