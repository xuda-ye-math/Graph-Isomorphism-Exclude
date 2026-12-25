module

public import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.Lift

@[expose] public section

/-!
# Executing a mixed test with a separate auxiliary service

The charge counts actual recursion visits, terminal requests and a
tariff on each auxiliary request, using its actual number of letters.
The auxiliary implementation and its bit price remain separate.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Node

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Selection Module

variable {G ι Q F : Type} [Group G] [DecidableEq ι] [Field F] {t : ℕ}
    (M : Node.{0} G ι Q F t) (s : Scales) (a b : ℕ)

def tariff :=
  2^(Vector.State.factor * (Vector.omegaWeight M + s.d)) +
    2^(Vector.State.totalFactor * (Vector.omegaWeight M + s.d)) +
    2^(Vector.State.totalFactor * (Vector.omegaWeight M + s.d)) *
      (a * s.F^(letterFactor*6*b))

variable [Fintype Q] [DecidableEq Q] [DecidableEq G] [DecidableEq F] [Finite G] [Finite F]
    (hd : 5 ≤ s.d) (hg : Gamma s.d M.initialGroup) (hD : M.degree ≤ s.d^10)
    (hp : M.degree ≤ 2^t) (ht : 0 < t) (ht' : t ≤ 100000*s.r^2)
    {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (e : Basis (Fin k) (ZMod p) F)
    (aux : Auxiliary.Solver.{0,0} F)

def execute : Dispatch.Result M.solutions 0 (M.tariff s a b) := by
  let z := Vector.initial M s hd hg hD hp ht ht'
  let ops : Operations.{0} Q F := Operations.ofFieldBasis Q e
  let answer := z.execute e aux ops
  let fee := z.charge e aux ops (fun y => y.spanPrice a b)
  refine ⟨answer.answer,answer.sound,
    z.executedVisits e aux ops + z.executedRequests e aux ops + fee,?_⟩
  rw [add_zero,zero_add,mul_one]
  have h := Vector.effective_transport M s hd hg hD hp ht ht' e aux
  exact Nat.add_le_add (Nat.add_le_add h.2.2.1 h.2.2.2) (z.span_charge e aux ops a b rfl)

theorem execute_short :
    BudgetTest.Short (M.execute s a b hd hg hD hp ht ht' e aux).answer :=
  (Vector.effective_transport M s hd hg hD hp ht ht' e aux).2.1

end GI.Position.Batches.Mixed.Node
