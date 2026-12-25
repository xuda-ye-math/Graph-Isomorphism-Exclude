module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Model
public import GITheory.Bound.Enumeration.Scale
public import GIReduce.Bound.Height.Initial.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Cost.Trace
public import Isomorphism.Quartic.Model.Budgeted.Installed
public import GIReduce.Bound.Quartic.Exact.Funding.Solver

@[expose] public section

/-!
# One bound for all installed event streams

A local table can have a different call rate at every degree. Compare
the aggregate rates at their actual parameter scales by the funding
theorem, then cancel the common positive visit factor. This allows the
same polynomial to bound every reached node, regular or auxiliary.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Faithful.Ordinary.Frame.Enumeration.Model (plan)
open GI.Quartic.Model.Installed (localPlan)
open Regular Regular.ElementaryControl Regular.Comparison
open GI.Enumeration.Exact
open GI.Quartic.Large.Linear

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}

abbrev billing (b : Raised.Plan) (k op : ℕ) : Raised.Plan :=
  plan (Funding.fixed b k GI.Vector.Homogeneous.Relative.corePrice
    (Model.Installed.work op) (Model.Installed.bound op) (Model.Installed.rates op)) k

def Covers (d : ℕ) (t s : Raised.Plan) : Prop :=
  ∀ (n : ℕ), 0 < n → t.rules.prices.calls.eval (Scales.mk d).P n ≤
    s.rules.prices.calls.eval (GI.Enumeration.requestScale d) n

theorem billing_covers (b : Raised.Plan) (k op : ℕ) (hd : 5 ≤ d) :
    Covers d (plan (localPlan b k op d) k) (billing b k op) := by
  intro n hn
  have h := (Funding.calls_bound b k GI.Vector.Homogeneous.Relative.corePrice
    (Model.Installed.work op) (Model.Installed.calls op d) (Model.Installed.rates op)
    hd (Model.Installed.bound op) (GI.Faithful.Ordinary.Frame.Enumeration.Model.capped op d hd)).eval hn
  let t := plan (localPlan b k op d) k
  let s := billing b k op
  change (Rules.visitPower.product t.rules.prices.calls).eval (Scales.mk d).P n ≤
    (Rules.visitPower.product s.rules.prices.calls).eval (GI.Enumeration.requestScale d) n at h
  rw [Monomial.product_eval,Monomial.product_eval] at h
  have he : Rules.visitPower.eval (Scales.mk d).P n = n ^ (GI.Bound.HeightScale.visitExponent) := by
    simp only [Rules.visitPower,Monomial.eval,pow_zero,one_mul]
  rw [he] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos hn)

namespace Invocation

variable (a : Invocation U) {s : Raised.Plan}

/-- The actual parameter remains in the call rate until the comparison with
the fixed plan. Replacing both arguments of the original rate by N first
would leave a degree-dependent exponent on N. -/
theorem billedCount (x : (Jobs.family a.R t e hd k).Node)
    (hN : a.credit ≤ N) (hx : Reach a.P a.f a.root x) (hs : Covers d t s) :
    a.P.count a.f x + ((a.P.execute x).requests a.f).length ≤ capacity s N := by
  have hc := (a.count x hx).trans (Nat.pow_le_pow_left (a.measure_bound hN) _)
  have hr := a.P.requests x a.f (program_priced U.S U.h (GI.Faithful.Ordinary.Frame.Enumeration.Core.top U.S) a.L)
  have hu := hs _ ((by decide : 0 < 16).trans_le a.j.min_measure)
  refine Nat.add_le_add hc (hr.trans (Nat.mul_le_mul hc (hu.trans ?_)))
  unfold Initial.power
  rw [Nat.pow_add]
  exact s.rules.prices.calls.monotone (a.param_bound hN)
    (a.measure_bound hN)

theorem billedEvents (y : Mixed.Ticket a.R e) (hN : a.credit ≤ N) (hy : a.visited y)
    (hs : Covers d t s) : events (a.site y) ≤ capacity s N :=
  a.billedCount (.inl y) hN hy hs

end Invocation

end GI.Quartic.OrdinaryRAM
