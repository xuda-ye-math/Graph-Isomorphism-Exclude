module

public import Isomorphism.Quartic.Graph.Reprice
public import Isomorphism.Quartic.Graph.Table
public import GIReduce.Table.Quartic.Price

@[expose] public section

/-!
# One uniform interface to the listed primitive service

The actual search and chart exponents still use the internal degree d.
Only the price annotations in the type of the caller are made uniform.
The reduction has the same dialogue as the degree-indexed calculation.
-/

namespace GI.Quartic.Table

open GI.Bound GI.Tables GI.Tables.Fixed.Quartic

theorem reprice_metered {r : Rates} {d k : ℕ} {p : Prices}
    (M : PrimitiveService r d k) (u : Prices) (hd : 1 ≤ d)
    (hm : Metered (M.reduction hd) p) :
    Metered ((reprice M u).reduction hd) p := by
  intro G _ s R t f
  change Query.Within _ f ((reprice M u).program hd R t) _
  rw [reprice_program]
  exact hm R t f

def callerRates (r : Rates) : Rates :=
  { Fixed.Power.rates r 13 with localPrice := prices r }

def primitive (r : Rates) (d : ℕ) (hd : 5 ≤ d) : PrimitiveService (callerRates r) d 10 :=
  reprice (service r hd) (prices r)

theorem primitive_correct (r : Rates) (d : ℕ) (hd : 5 ≤ d) : (primitive r d hd).Correct :=
  service_correct r hd

def reduction (r : Rates) (d : ℕ) (hd : 5 ≤ d) :
    Reduction (PrimitiveCost.rates (callerRates r) 10) d :=
  (primitive r d hd).reduction ((by decide : 1 ≤ 5).trans hd)

theorem reduction_correct (r : Rates) (d : ℕ) (hd : 5 ≤ d) :
    (reduction r d hd).Correct :=
  (primitive r d hd).reduction_correct _ (primitive_correct r d hd)

theorem reduction_metered (r : Rates) (d : ℕ) (hd : 5 ≤ d) :
    Metered (reduction r d hd) (prices r) :=
  reprice_metered (service r hd) (prices r) ((by decide : 1 ≤ 5).trans hd)
    (metered_of_rates (tables r hd) (tables_priced r hd)
      (fun N _ => prices_bound (N := N) r hd))

end GI.Quartic.Table
