module

public import Isomorphism.SingleExponential.Caller
public import Isomorphism.SingleExponential.Entry
public import Isomorphism.SingleExponential.Evaluator

@[expose] public section

/-!
# Installing a table caller, an ordinary replay and a projection

The two ports have a common register reserve. Their fees come from
the exact frame and the projected question actually served at each
occurrence. This composition theorem keeps the three implementation
obligations explicit.
-/

namespace GI.SingleExponential

open GI.Graph.FirstPlans GI.Faithful.Ordinary GI.Tables GI.Bound
open GI.Quartic.Large (Solvers Entry Projections TopProgram)

theorem of_implementations {k : ℕ} {r : Rates} {T : ∀ d, 5 ≤ d → Reduction r d} (p : Prices)
    (correct : ∀ d hd, (T d hd).Correct) (priced : ∀ d hd, Table.Metered (T d hd) p)
    (L : Caller (GI.Graph.FirstPlans.Frame.outer 40) (Alternative.Direct.inner k) T)
    {c : Rules} (A : Solvers c) (Q : Entry.Replay k A)
    (layers : Monomial) (P : Projections c)
    (ha : ∀ d hd, (A d hd).Correct) (hp : ∀ d hd, (P d hd).Correct)
    (B : TopProgram k P) (work : ∀ d hd, Exact.Priced (A d hd))
    (proj : ∀ d hd, ProjectionPriced (P d hd) layers) :
    UniformSingleExponentialGI :=
  Table.of_caller p correct priced L
    (Large.intersectionsOfEntry A Q 0 layers P ha hp B work proj 0)

end GI.SingleExponential
