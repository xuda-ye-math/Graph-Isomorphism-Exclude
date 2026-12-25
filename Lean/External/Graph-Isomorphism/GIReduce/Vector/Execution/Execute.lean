module

public import GIReduce.Vector.Execution.Dispatch

@[expose] public section

/-!
# Weighted execution from the original data

Each recursive edge carries the basis returned by the generator
algorithm. The complete result and the list of questions at every
state agree exactly with those of the canonical recursion.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Vector

open GI.FiniteAlgebra GI.Tables GI.Selection GI.Primitive BudgetTest Module GI.FiniteAlgebra.Transport

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ} [Group G] [DecidableEq ι]
  [Field F]

namespace State

variable {W : Plan ι t} (z : State.{u} G P F W)

variable [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] [Finite G]

variable {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)

variable (aux : Auxiliary.Solver.{u,w} F) [Finite F] (ops : Operations.{u} P F)

def finishWith (next : z.N.NextWith z.roster) : z.N.Result :=
  z.N.finish z.roster ops W.positive (z.size.trans W.depth)
    (z.N.R.corrections z.N.D e z.N.a z.N.b z.N.x)
    ((z.detailed e).run (z.compute aux next))
    ((congrArg answers (z.compute_run e aux next)).trans (z.correct e _))

private theorem apply_same {A B : Type*} {P : A → Prop} (f : ∀ x, P x → B)
    {x y : A} {hx : P x} {hy : P y} (h : x = y) : f x hx = f y hy := by
  subst y
  rfl

theorem finishWith_eq (next : z.N.NextWith z.roster) :
    z.finishWith e aux ops next = z.step aux next e ops := by
  unfold finishWith step done
  exact apply_same (x := (z.detailed e).run (z.compute aux next))
    (y := z.relaxation e (z.dispatch aux next))
    (z.N.finish z.roster ops W.positive (z.size.trans W.depth)
    (z.N.R.corrections z.N.D e z.N.a z.N.b z.N.x))
    (hx := (congrArg answers (z.compute_run e aux next)).trans (z.correct e _))
    (hy := z.correct e (z.dispatch aux next)) (z.compute_run e aux next)

def execute (z : State.{u} G P F W) : z.N.Result :=
  z.finishWith e aux ops (fun i q h a => execute (z.descend i q h a))
termination_by z.N.degree
decreasing_by exact z.smaller i q h a

theorem execute_eq (z : State.{u} G P F W) : z.execute e aux ops = z.solve aux e ops := by
  rw [execute,solve]
  refine (z.finishWith_eq e aux ops (fun i q h a => execute e aux ops (z.descend i q h a))).trans ?_
  refine congrArg (fun next => z.step aux next e ops)
    (a₁ := fun i q h a => execute e aux ops (z.descend i q h a))
    (a₂ := fun i q h a => (z.descend i q h a).solve aux e ops) ?_
  funext i q h a
  exact execute_eq (z.descend i q h a)
termination_by z.N.degree
decreasing_by exact z.smaller i q h a

def below : z.N.NextWith z.roster :=
  fun i q h a => (z.descend i q h a).execute e aux ops

theorem below_eq : z.below e aux ops = z.down aux e ops := by
  funext i q h a
  exact (z.descend i q h a).execute_eq e aux ops

def logbook := (z.detailed e).requests (z.compute aux (z.below e aux ops))

theorem logbook_eq : (z.logbook e aux ops).map Sigma.fst = z.trace e (z.resolve aux e ops) := by
  rw [logbook,compute_trace,below_eq]
  rfl

def expense := (z.logbook e aux ops).length +
  z.N.finishing ops W.positive (z.size.trans W.depth)
    ((z.detailed e).run (z.compute aux (z.below e aux ops)))

theorem expense_eq : z.expense e aux ops = z.localCost e (z.resolve aux e ops) ops := by
  have h := congrArg List.length (z.logbook_eq e aux ops)
  rw [List.length_map] at h
  rw [expense,h,compute_run,below_eq]
  rfl

end State
end GI.Position.Batches.Mixed.Vector
