module

public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Funding

@[expose] public section

/-!
# Separate prices for the terminal work and its short requests

The tariff retains the same packet, degree and index limits. Its
work coefficient is fixed at the quartic scale. A call allowance
can still use the old scale internally, before the final export.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic.Model

open GI.Bound GI.Tables

def budgetRate (t : Raised.Plan) (w c : Monomial) (r : Rates) : Rules :=
  let b := RelativeRate.tariff t r
  {b with prices := {b.prices with
    work := (w.plus ⟨0,32768⟩).substitute (Reserve.size t).asWork
    calls := c.substitute (Reserve.size t)}}

variable {d : ℕ} (base : Raised.Plan) (k : ℕ) (find w c : Monomial) (r : Rates)

def budgeted : Raised.Plan :=
  let t := seed base k
  let q := budgetRate (Coverage.prepare t) w c r
  {base with other := (Reserve.fund t find q).other}

theorem budgetGrants (j : Internal d) :
    let t := plan (budgeted base k find w c r) k
    Reserve.Grants t find (budgetRate t w c r) j :=
  let t := seed base k
  let q := budgetRate (Coverage.prepare t) w c r
  Reserve.supply t find q (compareRate t) (Top.rules t.rates) j

theorem budgetSize (j : Internal d) :
    vectorSize (plan (budgeted base k find w c r) k) j = vectorSize (plan base k) j := rfl

private theorem extra_index (b x y : ℕ) :
    max b (max (max x b) y) = max b (max x y) := by omega

theorem budgetIndex :
    (rules (budgeted base k find w c r) k).index = (rules base k).index :=
  let t := seed base k
  let s := Coverage.prepare t
  extra_index s.depth t.other.index
    (Coverage.localRate s (compareRate t) (Top.rules t.rates)).index

end GI.Faithful.Ordinary.Frame.Quartic.Model
