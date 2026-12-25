module

public import GIReduce.Bound.Height.Initial.Scale
public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Controller
public import GIReduce.Bound.Quartic.Driver.Prices
public import GIReduce.Bound.Quartic.Driver.Accounting

@[expose] public section

/-!
# From local actions to a charged structural execution

A mixed execution is balanced at every callback, even for invalid
replies. Its visit count therefore multiplies only the local cost and
the number of queries. The limit on a single request is unchanged.
Positive mass suffices to enter the recursion, so an unfinished exact
frame can enter directly, independently of how lifts were registered.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Simple GI.Height GI.Tasks

set_option exponentiation.threshold 1024

variable {d k e : ℕ} {hd : 5 ≤ d} {j : Internal d} {R : Frame j}
    {t : Raised.Plan} {table q c : Rules}

/-- Preserve the original small request scale up to the final export. -/
def limits (c : Rules) (j : Internal d) : Query.Limits :=
  ⟨localWork c j,localCalls c j,c.prices.bits.eval (Scales.mk d).P j.measure⟩

theorem export_price (hd : 5 ≤ d) (f : ∀ z : R.Request c, z.val.Reply)
    (A : Query (fun z : R.Request c => z.val.Reply) j.Reply)
    (h : Query.Within (fun z => z.val.measure) f A (limits c j)) :
    Query.Within (fun z => z.val.measure) f A (GI.Quartic.limits c.prices d j.measure) :=
  ⟨h.1,h.2.1.trans (c.prices.calls.monotone (GI.Quartic.original_threshold hd) le_rfl),
    fun z hz => (h.2.2 z hz).trans
      (c.prices.bits.monotone (GI.Quartic.original_threshold hd) le_rfl)⟩

private theorem visits_eval (T N : ℕ) : Rules.visitPower.eval T N = N^(GI.Bound.HeightScale.visitExponent) := by
  rw [Rules.visitPower,Monomial.eval,pow_zero,one_mul]

theorem run_price (A : R.Execution c) (f : ∀ z : R.Request c, z.val.Reply)
    (models : GI.CFSG.Factors) (est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (hb : A.program.Balanced) (hp : A.program.Priced (localWork c j) (localCalls c j)) :
    Query.Within (fun z => z.val.measure) f A.run (limits c.aggregate j) := by
  have hc := A.count f models est hb
  refine ⟨?_,?_,fun z _ => z.property.bits⟩
  · rw [Execution.run,Query.localCost_bind,Query.localCost,add_zero]
    change _ ≤ (Rules.visitPower.product c.prices.work).eval (GI.Quartic.workScale d) j.measure
    rw [Monomial.product_eval,visits_eval]
    exact (A.program.localCost _ f hp).trans (Nat.mul_le_mul_right _ hc)
  rw [Execution.run,Query.requests_bind,Query.requests,List.append_nil]
  change _ ≤ (Rules.visitPower.product c.prices.calls).eval (Scales.mk d).P j.measure
  rw [Monomial.product_eval,visits_eval]
  exact (A.program.requests _ f hp).trans (Nat.mul_le_mul_right _ hc)

theorem expand_price (A : R.Execution c) (f : ∀ z : R.Request c.aggregate, z.val.Reply)
    (models : GI.CFSG.Factors) (est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (hb : A.program.Balanced) (hp : A.program.Priced (localWork c j) (localCalls c j)) :
    Query.Within (fun z => z.val.measure) f A.expand (limits c.aggregate j) :=
  Query.reindex_within Execution.widen f (bits := fun z => z.val.measure)
    (run_price A _ models est hb hp)

abbrev Dispatch (S : Core t hd k) (e : ℕ) (table : Rules) :=
  ∀ {j : Internal d} (R : Frame j), R.Exact → 0 < R.taskMass → Handlers R S e table

variable (S : Core t hd k) (h : Bounds t e table q) (T : ConfinedEquations hd k q)
    (D : Dispatch S e table)

def residual : Ordinary.Exact.Residual t.rules.aggregate d hd where
  expand _ F he hh :=
    let hm := F.unfinished_mass hd hh.unfinished
    (execution S h T (D F he hm) he hm).expand

theorem residual_correct : (residual S h T D).Correct :=
  fun _ F he hh f =>
    let hm := F.unfinished_mass hd hh.unfinished
    let L := D F he hm
    (execution S h T L he hm).expand_correct f (program_correct S h T L)

theorem residual_priced (j : Internal d) (F : Frame j) (he : F.Exact)
    (hh : F.Hard hd t.rules.aggregate) (f : ∀ z : F.Request t.rules.aggregate, z.val.Reply) :
    Query.Within (fun z => z.val.measure) f ((residual S h T D).expand j F he hh)
      (limits t.rules.aggregate j) :=
  let hm := F.unfinished_mass hd hh.unfinished
  let L := D F he hm
  expand_price (execution S h T L he hm) f S.models S.estimates
    (program_balanced S h T L) (program_priced S h T L)

def registered : Ordinary.Exact.Registered t.rules.aggregate d hd S.order where
  expand j F _ _ he hh := (residual S h T D).expand j F he hh.toHard

theorem registered_correct : (registered S h T D).Correct :=
  fun j F _ _ he hh => residual_correct S h T D j F he hh.toHard

theorem registered_priced (j : Internal d) (F : Frame j) (P : F.Register)
    (hr : ∀ i k, F.lift i k = P.lift i k) (he : F.Exact)
    (hh : Matching.Blocked F hd t.rules.aggregate S.order)
    (f : ∀ z : F.Request t.rules.aggregate, z.val.Reply) :
    Query.Within (fun z => z.val.measure) f ((registered S h T D).expand j F P hr he hh)
      (GI.Quartic.limits t.rules.aggregate.prices d j.measure) :=
  export_price hd f _ (residual_priced S h T D j F he hh.toHard f)

end GI.Faithful.Ordinary.Frame.Quartic
