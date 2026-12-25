module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Rates
public import GIReduce.Bound.Ordinary.Enlarge.QuarticTop.Scale

@[expose] public section

/-!
# Structural services independent of local vector work

The small-order affine solver is used only under its original size
promise. The unrestricted top calculation is supplied independently.
The existing ordinary child ports and interval tests then apply to
the reached mixed tickets without a bound on that calculation.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Simple GI.Height GI.Tasks GI.Faithful.Inflated

variable {d k e : ℕ} {hd : 5 ≤ d} {j u : Internal d} {R : Frame j} {F : Frame u}
    {t : Raised.Plan}

structure Core (t : Raised.Plan) (hd : 5 ≤ d) (k : ℕ) where
  order : ExceptionalOrder.{0} d t.a
  models : GI.CFSG.Factors
  estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor
  tables : Tables.Reduction t.rates d
  correct : tables.Correct
  priced : tables.Priced
  affine : AffineSolver d k
  bounded : affine.Priced t.b

def localWork (c : Rules) (j : Internal d) := c.prices.work.eval (GI.Quartic.workScale d) j.measure

def localCalls (c : Rules) (j : Internal d) := c.prices.calls.eval (Scales.mk d).P j.measure

theorem previous_work (hd : 5 ≤ d) (q : Rules) (j : Internal d) :
    Raised.Late.work q j ≤ localWork q j :=
  GI.Quartic.old_eval_le hd _ _

namespace Core

variable (S : Core t hd k) (price : Mixed.Budget t e)

def kit (j : Internal d) : Raised.Kit t.a t.rates t.domain t.depth t.rules j :=
  ⟨S.order,S.models,S.tables,S.correct,S.priced,t.grant j⟩

include S price in
theorem scope (y : Mixed.Ticket R e) : R.Raised y.frame t.domain t.depth :=
  Mixed.Reached.raised S.models S.estimates price y.reached y.compact

universe i

def ports (y : Mixed.Ticket R e) (X : Tariff.Auxiliary.{i}) :
    OrdinaryPorts (Mixed.family R e X) (.inl y) y.frame y.exact hd where
  send z := y.childPort price X z.frame (z.edge S.order S.models S.estimates)

/-- The late comparison and both restoration calls can send an arbitrary
certified ordinary child to the same recursive address space. -/
def sends (price : Mixed.Budget t e) (y : Mixed.Ticket R e) (X : Tariff.Auxiliary.{i}) :
    y.frame.Sends (Mixed.family R e X) (.inl y) t.a :=
  fun G edge => y.childPort price X G edge

end Core

end GI.Faithful.Ordinary.Frame.Quartic
