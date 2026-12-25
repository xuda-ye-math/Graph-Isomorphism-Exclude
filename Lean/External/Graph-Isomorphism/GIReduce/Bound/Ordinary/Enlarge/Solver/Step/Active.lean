module

public import GIReduce.Bound.Ordinary.Enlarge.Solver.Routes.ChainPrice
public import GIReduce.Bound.Height.Equations.Resolver

@[expose] public section

/-!
# The ordinary controller before late and active calls

The upper search, first projected part and elementary top cases
are actual queries. Their callback lists record only positive
ordinary jobs, late projections and active affine equations.
These three kinds of work are priced in a common scope.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Bound GI.Tasks GI.Faithful.Inflated

variable {d a k b : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {C c q : Rules} {ht : F.Exact} {hd : 5 ≤ d} {r : Tables.Rates}
    {v w : Monomial}

structure ActiveStep (v w : Monomial)
    (g : ∀ p : F.Open ht hd k, R.ShortProgram C p.Reply) where
  body : R.ShortProgram C u.Reply
  visits : R.ShortAnswers C → List (F.Open ht hd k)
  valid : ∀ f, ValidShort f body →
    (∀ p ∈ visits f, ValidShort f (g p) → p.Good ((g p).run f)) → u.Good (body.run f)
  short : ∀ f, Tables.Compact u.degree (body.run f)
  inside : ∀ f p, p ∈ visits f → p.Inside
  work : ∀ f, body.localCost f ≤ v.eval (Scales.mk d).F u.measure +
    ((visits f).map (fun p => (g p).localCost f)).sum
  calls : ∀ f, (body.requests f).length ≤ w.eval (Scales.mk d).P u.measure +
    ((visits f).map (fun p => ((g p).requests f).length)).sum
  charge : ∀ f, ((visits f).map Open.allowance).sum ≤ 2^18 * F.taskMass
  equations : ∀ f, ((visits f).map Open.equations).sum ≤ 12 * F.taskMass
  count : ∀ f, (visits f).length ≤ (7+6*F.taskMass)*2

def active (A : AffineSolver d k) (ha : A.Priced b) (fee : Monomial)
    (L : Router u a r c) (S : F.EquationKit hd k q v w)
    (B : R.Bridge F C (simultaneous c q))
    (g : ∀ p : F.Open ht hd k, R.ShortProgram C p.Reply) :
    ActiveStep (Bridge.activeWork b a r fee (v.substitute copySize))
      (Bridge.activeCalls a r (w.substitute copySize)) g :=
  let n := fee.eval (Scales.mk d).F u.measure
  let H := L.simultaneous q
  let U := S.resolver B g
  { body := (B.applied A ha n H U).body
    visits := B.activeVisits A ha n H U
    valid := B.active_valid A ha n H U
    short := B.network_short A ha n H (fun p => (U p).body)
    inside := B.active_inside A ha n H U
    work f := (B.active_priced A ha fee H U f).1
    calls f := (B.active_priced A ha fee H U f).2
    charge := B.active_allowance A ha n H U
    equations := B.active_equations A ha n H U
    count := B.active_length A ha n H U }

end GI.Faithful.Ordinary.Frame
