module

public import Isomorphism.First.Alternative.Promoted.Services
public import GIReduce.Graph.Strategy

@[expose] public section

/-!
# The registered graph strategy without either entrance scan

The graph table family, all rate parameters and the projection
implementation are identical to those of the registered strategy.
Only the cut and whole-cover calls change.
-/

noncomputable section
namespace GI.Graph.FirstPlans.Alternative.Promoted

open GI.Faithful GI.Tables GI.Faithful.Ordinary.Exact.Unrestricted

structure Family where
  pick : TerminalSelector := initialSelector
  rules : Ordinary.Rules
  operation : ℕ
  layers : Bound.Monomial
  direct : ℕ
  rates : Rates
  multiplicity : ℕ
  tables : ∀ d, 5 ≤ d → Reduction rates d
  tableCorrect : ∀ d hd, (tables d hd).Correct
  tablePrice : ∀ d hd, (tables d hd).Priced
  solver : ∀ d, 5 ≤ d → Ordinary.Exact.Solver rules d
  solverCorrect : ∀ d hd, (solver d hd).Correct
  solverPrice : ∀ d hd, (solver d hd).Priced
  rest : ∀ d, 5 ≤ d → Services (parameters rules operation layers direct) d
  restCorrect : ∀ d hd, (rest d hd).Correct
  restPrice : ∀ d hd, (rest d hd).Priced

namespace Family

variable (B : Family)

def params := parameters B.rules B.operation B.layers B.direct

def strategy : Graph.Strategy where
  params := B.params
  rates := B.rates
  multiplicity := B.multiplicity
  tables := B.tables
  services d hd := Ordinary.Exact.Unrestricted.services B.pick hd (B.solver d hd) (B.rest d hd)
  tableCorrect := B.tableCorrect
  tablePrice := B.tablePrice
  serviceCorrect d hd := Ordinary.Exact.Unrestricted.correct B.pick hd (B.solver d hd) (B.rest d hd) (B.solverCorrect d hd) (B.restCorrect d hd)
  servicePrice d hd := Ordinary.Exact.Unrestricted.priced B.pick hd (B.solver d hd) (B.rest d hd) (B.solverPrice d hd) (B.restPrice d hd)

theorem first (d : ℕ) (hd : 5 ≤ d) (x : Faithful.Input d) (hs : 1 < x.degree)
    (hp : (Scales.mk d).P < x.degree+2) :
    (B.strategy.services d hd).cut.expand x hs hp =
      (B.solver d hd).perform B.operation (B.pick.choose hd x hs) hs.le := rfl

theorem second (d : ℕ) (hd : 5 ≤ d) (j : Internal d) :
    (B.strategy.services d hd).ordinary.expand j =
      Query.reindex (Ordinary.asSecond B.operation j)
        ((B.solver d hd).expand j (Ordinary.whole j) (Ordinary.whole_exact j)) := rfl

end Family

end GI.Graph.FirstPlans.Alternative.Promoted
