module

public import GIReduce.Vector.Execution.Tree

@[expose] public section

/-!
# Correctness and request count with generated child bases

The input contains no basis oracle. All descendant bases come from
Schreier lists, lifted products and canonical row reduction. The two
remaining requests to external algorithms are auxiliary subspace
transport and linear transport on a solvable group.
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

theorem execute_bound (hz : z.N.degree = W.D) :
    let out := (z.execute e aux ops).answer
    answers out = z.N.solutions ∧ Short out ∧
      z.executedVisits e aux ops ≤ 2^(factor*z.scale) ∧
      z.executedRequests e aux ops ≤ 2^(totalFactor*z.scale) := by
  dsimp only
  rw [z.execute_eq e aux ops,z.executedVisits_eq e aux ops,z.executedRequests_eq e aux ops]
  exact z.transport aux e ops hz

end State

variable [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] [Finite G]

variable (N : Node.{u} G ι P F t) (s : Scales)
    (hd : 5 ≤ s.d) (hg : Gamma s.d N.initialGroup) (hD : N.degree ≤ s.d^10)
    (hp : N.degree ≤ 2^t) (ht : 0 < t) (ht' : t ≤ 100000*s.r^2)
    (aux : Auxiliary.Solver.{u,w} F)
variable {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)
variable [Finite F] (ops : Operations.{u} P F)


include hd hg hD hp ht ht' in
theorem generated_transport :
    let z := initial N s hd hg hD hp ht ht'
    let out := (z.execute e aux ops).answer
    answers out = mixedSet (N.D.action.comap N.η) N.C N.x N.y ∧ Short out ∧
      z.executedVisits e aux ops ≤ 2^(State.factor*(omegaWeight N+s.d)) ∧
      z.executedRequests e aux ops ≤ 2^(State.totalFactor*(omegaWeight N+s.d)) :=
  (initial N s hd hg hD hp ht ht').execute_bound e aux ops rfl

end GI.Position.Batches.Mixed.Vector
