module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Quartic.Exact.Intersection
public import GIReduce.Bound.Quartic.Inflation.Classified

@[expose] public section

/-!
# Exact intersection with the normal-chain projection algorithm

The ordinary projection uses its own logarithmic index exponent. The
classification hypothesis supplies the affine procedure at that exponent.
Both the ordinary and cyclic parts use the same local operation allowance.
-/

noncomputable section

namespace GI.Quartic.Exact

open GI.Bound GI.Faithful GI.Faithful.Ordinary

def layers (k e : ℕ) : Monomial := Cyclic.price e (Inflation.classifiedPrice k e)

def projection (main : GI.CFSG.Factors) (d k e : ℕ) :
    Projection d k :=
  Cyclic.projection (Inflation.classified main d k e) (Inflation.classified_correct main d k e) e

theorem projection_correct (main : GI.CFSG.Factors) (d k e : ℕ) :
    (projection main d k e).Correct :=
  Cyclic.correct _ (Inflation.classified_correct main d k e) e

theorem projection_priced (main : GI.CFSG.Factors) {d : ℕ} (hd : 5 ≤ d)
    (k e : ℕ) : ProjectionPriced (projection main d k e) (layers k e) :=
  Cyclic.priced hd _ (Inflation.classified_correct main d k e) e
    (Inflation.classified_priced main hd k e)

variable {d : ℕ} {c : Rules} (hd : 5 ≤ d) (pick : Choose d) (A : Ordinary.Exact.Solver c d)
    (main : GI.CFSG.Factors) (e : ℕ)

def assembled : Quartic.Services (parameters c e (layers c.index e)) d :=
  services hd pick A e (layers c.index e) (projection main d c.index e)

theorem assembled_correct (h : A.Correct) : (assembled hd pick A main e).Correct :=
  correct hd pick A _ _ _ h (projection_correct main d c.index e)

theorem assembled_priced (h : Priced A) : (assembled hd pick A main e).Priced :=
  priced hd pick A _ _ _ h (projection_priced main hd c.index e)

/-- Only the two properties of the exact frame solver remain. The
terminal split can use the fixed block construction or any other
selector that supplies the same checked estimates. -/
theorem from_solver (c : Rules) (operation direct : ℕ) :
    let p := parameters c operation (layers c.index operation)
    ∃ a b : ℕ, ∀ (d : ℕ) (hd : 5 ≤ d) (pick : Choose d)
      (A : Ordinary.Exact.Solver c d) (main : GI.CFSG.Factors),
      A.Correct → Priced A → ∀ x : Faithful.Input d,
        let r := (assembled hd pick A main operation).solve hd direct x
        x.Good r.answer ∧ (r.answer = none ↔ ¬ ∃ g, g ∈ x.quotientTarget) ∧
        r.tree.degree = x.degree ∧
        r.tree.Branches (requestScale d) p.price.calls.param p.price.calls.size ∧
        r.tree.cost ≤ QuarticBudget 1 a b x.degree d := by
  obtain ⟨a, b, h⟩ := intersection c (Inflation.classifiedPrice c.index operation)
    operation operation direct
  refine ⟨a, b, ?_⟩
  intro d hd pick A main ha hp x
  exact h d hd pick A _ (Inflation.classified_correct main d c.index operation)
    ha hp (Inflation.classified_priced main hd c.index operation) x

end GI.Quartic.Exact
