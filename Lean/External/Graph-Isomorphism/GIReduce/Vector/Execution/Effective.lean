module

public import GIReduce.Vector.Execution.Scan
public import GIReduce.Position.Batches.Mixed.Effective

@[expose] public section

/-!
# Weighted transport with the computed solvable decomposition

The only remaining algorithm parameter is the solver for auxiliary
spans. Specialization to a complete permutation scan removes even this
input. Small leaf counts in the linear service do not yet price its
local routines.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Vector

open GI.FiniteAlgebra GI.Tables GI.Selection GI.Primitive BudgetTest Module GI.FiniteAlgebra.Transport

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ} [Group G] [DecidableEq ι]
  [Field F]

variable [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] [Finite G] [Finite F]
  (N : Node.{u} G ι P F t) (s : Scales)
  (hd : 5 ≤ s.d) (hg : Gamma s.d N.initialGroup) (hD : N.degree ≤ s.d^10)
  (hp : N.degree ≤ 2^t) (ht : 0 < t) (ht' : t ≤ 100000*s.r^2)
  {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)

include hd hg hD hp ht ht' in
theorem effective_transport (aux : Auxiliary.Solver.{u,w} F) :
    let z := initial N s hd hg hD hp ht ht'
    let ops : Operations.{u} P F := Operations.ofFieldBasis P e
    let out := (z.execute e aux ops).answer
    answers out = mixedSet (N.D.action.comap N.η) N.C N.x N.y ∧ Short out ∧
      z.executedVisits e aux ops ≤ 2^(State.factor*(omegaWeight N+s.d)) ∧
      z.executedRequests e aux ops ≤ 2^(State.totalFactor*(omegaWeight N+s.d)) :=
  generated_transport N s hd hg hD hp ht ht' aux e (Operations.ofFieldBasis P e)

include hd hg hD hp ht ht' in
theorem scanned_transport :
    let z := initial N s hd hg hD hp ht ht'
    let ops : Operations.{u} P F := Operations.ofFieldBasis P e
    let out := (z.execute e (Auxiliary.scanSolver e) ops).answer
    answers out = mixedSet (N.D.action.comap N.η) N.C N.x N.y ∧ Short out ∧
      z.executedRequests e (Auxiliary.scanSolver e) ops ≤
        2^(State.totalFactor*(omegaWeight N+s.d)) ∧
      z.scanTests e ops ≤
        2^(State.totalFactor*(omegaWeight N+s.d)+(24*letterFactor)*(s.d*s.r)) := by
  intro z ops out
  obtain ⟨he,hs,_,hc⟩ := effective_transport N s hd hg hD hp ht ht' e (Auxiliary.scanSolver e)
  exact ⟨he,hs,hc,z.scanTests_le e ops rfl⟩

end GI.Position.Batches.Mixed.Vector
