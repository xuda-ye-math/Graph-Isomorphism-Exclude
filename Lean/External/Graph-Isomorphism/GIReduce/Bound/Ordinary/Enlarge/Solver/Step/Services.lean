module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Step.Tariff

@[expose] public section

/-!
# Uniform local services for the ordinary step

Choose the actual projection router and one uniform elementary
table for every exact frame. The same data operate on temporary
two-copy frames. The remaining callbacks are already in the root
language, including when the current frame is a proper descendant.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Bound GI.Tasks GI.Faithful.Inflated

variable {d a k b : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {C c q : Rules} {ht : F.Exact} {hd : 5 ≤ d} {r : Tables.Rates}
    {v w : Monomial}

namespace Tariff

variable (t : Tariff)

structure Services (hd : 5 ≤ d) (k : ℕ) where
  order : Simple.ExceptionalOrder.{0} d t.a
  models : GI.CFSG.Factors
  estimates : Height.OuterBudget.EstimatesAt GI.CFSG.Scale.floor
  tables : Tables.Reduction t.r d
  correct : tables.Correct
  priced : tables.Priced
  affine : AffineSolver d k
  bounded : affine.Priced t.b
  top : ∀ {u : Internal d} (F : Frame u), F.Exact →
    F.EquationTop hd k t.equations t.equationWork t.equationCalls

namespace Services

variable {t} (S : t.Services hd k)

def router (u : Internal d) : Router u t.a t.r t.primary where
  order := S.order
  models := S.models
  tables := S.tables
  correct := S.correct
  priced := S.priced
  resources := Stage.resources t.a t.r ⟨0,0⟩ ⟨0,0⟩ 0 u

def start (h : R.Scope F t.domain)
    (g : ∀ p : F.Open ht hd k, R.ShortProgram t.rules p.Reply) :
    ActiveStep t.routeWork t.routeCalls g :=
  active S.affine S.bounded t.fee (S.router u)
    (EquationKit.ofFamily S.top ht) (t.bridge h) g

universe n i

variable {B : Branch.{n,i,0}} {x : B.Node}
    {go : B.Calls (fun z : R.Request t.rules => z.val.Reply) x}

abbrev Residual (go : B.Calls (fun z : R.Request t.rules => z.val.Reply) x)
    (F : Frame u) (ht : F.Exact) (hd : 5 ≤ d) (k : ℕ) :=
  RemainingCases go F ht hd k (t.other.prices.work.eval (Scales.mk d).F j.measure)
    (t.other.prices.calls.eval (Scales.mk d).P j.measure)

def ordinary (h : R.Scope F t.domain) (H : OrdinaryPorts B x F ht hd)
    (L : Residual go F ht hd k) (hl : B.label x = F.taskLabel)
    (hm : B.mass x = F.taskMass) (he : u.Reply = B.Reply x)
    (hg : ∀ y, u.Good y → B.Good x (cast he y)) :
    Branch.Action go (t.rules.prices.work.eval (Scales.mk d).F j.measure)
      (t.rules.prices.calls.eval (Scales.mk d).P j.measure) :=
  let p := S.start h (fun q => (L.resolve H q).body)
  (ActiveStep.action (L.resolve H) p hl hm he hg).widen go
    (t.work (F := F) hd h.measure) (t.calls (F := F) h.measure)

end Services

end Tariff

end GI.Faithful.Ordinary.Frame
