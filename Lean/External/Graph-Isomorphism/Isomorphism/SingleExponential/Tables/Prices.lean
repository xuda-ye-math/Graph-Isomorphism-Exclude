module

public import GIReduce.Table.SingleExponential.Reduction
public import GIReduce.Bound.SingleExponential.Prices
public import Isomorphism.SingleExponential.Intersections

@[expose] public section

/-!
# Prices of the graph call

The graph invokes this table once. Its three bounds can all be evaluated
at the work scale. The internal solver already satisfies the stronger
bounds at the request scale.
-/

namespace GI.SingleExponential.Table

open GI.Tables GI.Bound

def graphPrices (p : Prices) : Prices :=
  ⟨p.work.asWork,p.calls.asWork,p.bits.asWork⟩

noncomputable def prices := graphPrices rates.localPrice

theorem of_priced {d : ℕ} (hd : 5 ≤ d) {r : Rates} {T : Reduction r d}
    (hp : T.Priced) : Metered T (graphPrices r.localPrice) := by
  intro G _ s R t f
  have h := hp R t f
  exact ⟨h.1.trans (as_work _ hd _),h.2.1.trans (as_work _ hd _),
    fun q hq => (h.2.2 q hq).trans (as_work _ hd _)⟩

theorem reduction_metered (main : GI.CFSG.Factors) (d : ℕ) (hd : 5 ≤ d) :
    Metered (reduction main d hd) prices :=
  of_priced hd (reduction_priced main d hd)

end GI.SingleExponential.Table
