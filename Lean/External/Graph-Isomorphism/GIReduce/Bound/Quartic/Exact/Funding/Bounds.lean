module

public import GIReduce.Bound.Quartic.Exact.Funding.Budget
public import GIReduce.Bound.Quartic.Exact.Funding.Compare
public import GIReduce.Bound.Quartic.Driver.Accounting

@[expose] public section

/-!
# Pricing the whole mixed traversal with one request scale

Changing the terminal call allowance affects just one summand of the
request count. Neither the single-request restrictions nor the work
monomial are affected. All factors from the mixed path and the visit
bound are fixed before choosing a group degree.
-/

noncomputable section

namespace GI.Quartic.Exact.Funding

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Quartic
open GI.Faithful.Ordinary.Frame.Quartic.Model (seed plan budgeted)

variable (base : Raised.Plan) (k : ℕ) (find w c : Monomial) (r : Tables.Rates)

def hardRules : Rules :=
  (plan (budgeted base k find w c r) k).rules.aggregate

private def calls (t : Raised.Plan) (c : Monomial) : Monomial :=
  let u := Coverage.prepare t
  let cc := c.substitute (Reserve.size u)
  let extra := Coverage.localRate u (compareRate t) (Top.rules t.rates)
  let one := ((t.other.prices.calls.plus cc).plus extra.prices.calls).plus
    ((Raised.comparisonCalls u.a u.domain u.rates).plus ⟨0,1⟩)
  Rules.visitPower.product (((Monomial.mk 0 4).substitute u.domain).product one)

theorem calls_bound {d : ℕ} (hd : 5 ≤ d) (b : Monomial)
    (h : ∀ n, 16 ≤ n → c.eval (Scales.mk d).P n ≤ b.eval (requestScale d) n) :
    Below (Scales.mk d).P (requestScale d)
      (hardRules base k find w c r).prices.calls
      (hardRules base k find w (cover b) r).prices.calls := by
  let t := seed base k
  change Below (Scales.mk d).P (requestScale d) (calls t c) (calls t (cover b))
  have eq := Below.same (original_threshold hd)
  have hu := request_pos d
  have hm := Below.from_eval (Scales.mk d).P_pos (two_le_request hd) h
  have hc := hm.substitute (eq (Reserve.size (Coverage.prepare t))) hu
  exact (eq _).product ((eq _).product
    ((((eq _).plus hc hu).plus (eq _) hu).plus (eq _) hu))

theorem request_bound {d : ℕ} (hd : 5 ≤ d) (b : Monomial)
    (h : ∀ n, 16 ≤ n → c.eval (Scales.mk d).P n ≤ b.eval (requestScale d) n)
    (j : Internal d) :
    localCalls (hardRules base k find w c r) j ≤
      (hardRules base k find w (cover b) r).prices.calls.eval (requestScale d) j.measure :=
  (calls_bound base k find w c r hd b h).eval ((by decide : 0 < 16).trans_le j.min_measure)

end GI.Quartic.Exact.Funding
