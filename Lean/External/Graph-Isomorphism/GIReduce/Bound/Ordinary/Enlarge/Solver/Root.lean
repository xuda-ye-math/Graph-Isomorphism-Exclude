module

public import GIReduce.Bound.Height.Initial.Scale
public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Vector
public import GIReduce.Bound.Ordinary.Enlarge.Paths.Promotion

@[expose] public section

/-!
# Closing mixed structural recursion at an ordinary root

The node budget is a single polynomial of the original measure.
Only the work and request counts are multiplied. Neither the price
of an individual packet nor its index allowance is multiplied by
the size of the tree.
-/

namespace GI.Faithful.Ordinary

open GI.Bound GI.Tasks GI.Height

set_option exponentiation.threshold 1024

noncomputable def Rules.visitPower : Monomial := ⟨0,GI.Bound.HeightScale.visitExponent⟩

noncomputable def Rules.aggregate (c : Rules) : Rules := { c with prices :=
  ⟨Rules.visitPower.product c.prices.work,Rules.visitPower.product c.prices.calls,c.prices.bits⟩ }

namespace Frame

universe u v

variable {d : ℕ} {j : Internal d} (F : Frame j) (c : Rules)

/-- A typed entry point. The root answer is the original answer
itself, with no postprocessing function supplied by a caller. -/
structure Execution where
  B : Branch.{u,v,0}
  root : B.Node
  label : B.label root = F.taskLabel
  mass : B.mass root = F.taskMass
  result : B.Reply root = j.Reply
  good : ∀ y, B.Good root y → j.Good (cast result y)
  program : B.Program (fun z : F.Request c => z.val.Reply)

namespace Execution

variable {F c} (A : F.Execution c) (f : ∀ z : F.Request c, z.val.Reply)
    (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)

noncomputable def run : Query (fun z : F.Request c => z.val.Reply) j.Reply :=
  (A.program.execute A.root).bind fun y => .done (cast A.result y)

theorem correct (hc : A.program.Correct (fun z y => z.val.Good y))
    (hf : ∀ z ∈ A.run.requests f, z.val.Good (f z)) :
    j.Good (A.run.run f) := by
  simp only [run,Query.run_bind,Query.run]
  simp only [run,Query.requests_bind,Query.requests,List.append_nil] at hf
  exact A.good _ (A.program.correct _ f hc hf)

include main estimates

theorem count (hb : A.program.Balanced) :
    A.program.count f A.root ≤ j.measure^(GI.Bound.HeightScale.visitExponent) := by
  apply A.program.count_pow A.root f hb (K := GI.Bound.HeightScale.rankPower)
  · exact (by decide : 1 ≤ 16).trans j.min_measure
  · rw [A.label]
    intro he
    cases he
  · rw [A.label]
    exact (Nat.le_succ _).trans (F.taskLabel_rank main estimates)
  · rw [A.mass]
    exact_mod_cast F.taskMass_degree.trans (Nat.pow_le_pow_left j.degree_le_measure 2)
  · exact le_rfl

omit main estimates in
private theorem visits_eval (T N : ℕ) : Rules.visitPower.eval T N = N^(GI.Bound.HeightScale.visitExponent) := by
  rw [Rules.visitPower,Monomial.eval,pow_zero,one_mul]

theorem priced (hb : A.program.Balanced)
    (hp : A.program.Priced (c.prices.work.eval (Scales.mk d).F j.measure)
      (c.prices.calls.eval (Scales.mk d).P j.measure)) :
    Query.Within (fun z => z.val.measure) f A.run
      (c.aggregate.prices.limits (Scales.mk d) j.measure) := by
  have hc := A.count f main estimates hb
  refine ⟨?_,?_,fun z _ => z.property.bits⟩
  · rw [run,Query.localCost_bind,Query.localCost,add_zero,Prices.limits,Rules.aggregate,
      Monomial.product_eval,visits_eval]
    exact (A.program.localCost _ f hp).trans (Nat.mul_le_mul_right _ hc)
  rw [run,Query.requests_bind,Query.requests,List.append_nil]
  change _ ≤ (Rules.visitPower.product c.prices.calls).eval (Scales.mk d).P j.measure
  rw [Monomial.product_eval,visits_eval]
  exact (A.program.requests _ f hp).trans (Nat.mul_le_mul_right _ hc)

end Execution

end Frame

end GI.Faithful.Ordinary
