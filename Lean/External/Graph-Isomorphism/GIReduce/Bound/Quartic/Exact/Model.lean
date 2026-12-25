module

public import GITheory.FPT.Classification
public import GIReduce.Bound.Quartic.Exact.Core
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Model

@[expose] public section

/-!
# Faithful intersection from the two active structural algorithms

The chosen structural plan fixes the rates of both passes. Classification
provides the models, order estimates and the small-index affine solver.
The active algorithms supply the linear and orbit actions inside the
mixed recursion. No structural price assumption is required here.
-/

noncomputable section

namespace GI.Quartic.Exact.Model

open GI.Faithful GI.Faithful.Ordinary

variable {d : ℕ} (base : Frame.Raised.Plan) (k : ℕ)

def plan (e : ℕ) : Parameters :=
  let c := Frame.Quartic.Model.rules base k
  parameters c e (layers c.index e)

abbrev Actions (hd : 5 ≤ d) :=
  Frame.Quartic.Active (Frame.Quartic.Model.plan base k) (Frame.Quartic.Model.width base k) hd k

variable (main : GI.CFSG.Factors) (hd : 5 ≤ d) (A : Actions base k hd)
    (pick : Choose d) (e : ℕ)

def services : Quartic.Services (plan base k e) d :=
  assembled hd pick (Frame.Quartic.Model.solver base k main hd A) main e

theorem correct : (services base k main hd A pick e).Correct :=
  assembled_correct hd pick _ main e (Frame.Quartic.Model.solver_correct base k main hd A)

theorem priced : (services base k main hd A pick e).Priced :=
  assembled_priced hd pick _ main e (Frame.Quartic.Model.solver_priced base k main hd A)

def expansion : Expansion (plan base k e) d :=
  ((services base k main hd A pick e).passes hd).expansion hd

theorem expansion_correct : (expansion base k main hd A pick e).Correct :=
  (services base k main hd A pick e).expansion_correct hd (correct base k main hd A pick e)

theorem expansion_priced : (expansion base k main hd A pick e).Priced :=
  (services base k main hd A pick e).expansion_priced hd
    (correct base k main hd A pick e).projection (priced base k main hd A pick e)

/-- Uniform degree and size exponents for arbitrary active algorithms
and terminal selectors. Each recursive edge passes the quartic test. -/
theorem charged (operation direct : ℕ) :
    let p := plan base k operation
    ∃ a b : ℕ, ∀ (main : GI.CFSG.Factors) (d : ℕ) (hd : 5 ≤ d)
      (A : Actions base k hd) (pick : Choose d) (x : Faithful.Input d),
      let r := ((expansion base k main hd A pick operation).driver direct hd).solve x
      x.Good r.answer ∧ (r.answer = none ↔ ¬ ∃ g, g ∈ x.quotientTarget) ∧
      r.tree.degree = x.degree ∧
      r.tree.Branches (requestScale d) p.price.calls.param p.price.calls.size ∧
      r.tree.cost ≤ QuarticBudget 1 a b x.degree d := by
  obtain ⟨a, b, h⟩ := from_solver (Frame.Quartic.Model.rules base k) operation direct
  refine ⟨a, b, ?_⟩
  intro main d hd A pick x
  exact h d hd pick _ main (Frame.Quartic.Model.solver_correct base k main hd A)
    (Frame.Quartic.Model.solver_priced base k main hd A) x

end GI.Quartic.Exact.Model
