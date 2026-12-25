module

public import GIReduce.Algebra.Finite.Cost.Bounds.Rates

@[expose] public section

/-!
# Charging a service on every visited stage of the computed selector

The procedure follows the stage moves of the existing selector. Each
restart and each growth is charged at the new stage, with the fresh
compressed lists belonging to that stage.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] [DecidableEq P]
    {N : Frame.{u,v} p P} {c : Capacity P} {h : ℕ} {rate : ℕ}

open Frame.Stage

def stageSum (hn : 0 < N.dimension) (fee : N.Stage → Fee rate) :
    ∀ (k : ℕ) (X : N.Stage), X.rank < k → ℕ
  | 0, _, hx => False.elim (Nat.not_lt_zero _ hx)
  | k+1, X, hx =>
    (fee X).val +
      match X.step hn with
      | .done _ => 0
      | .grow Y he ht =>
        stageSum hn fee k Y (Nat.lt_of_lt_of_le (grow_lt he ht) (Nat.le_of_lt_succ hx))
      | .restart Y ht =>
        stageSum hn fee k Y (Nat.lt_of_lt_of_le (restart_lt ht) (Nat.le_of_lt_succ hx))

theorem stageSum_bound (hn : 0 < N.dimension) (fee : N.Stage → Fee rate) :
    ∀ (k : ℕ) (X : N.Stage) (hx : X.rank < k),
    stageSum hn fee k X hx ≤ (run hn k X hx).visits * rate
  | 0, _, hx => False.elim (Nat.not_lt_zero _ hx)
  | k+1, X, hx => by
    rw [stageSum,run]
    cases X.step hn with
    | done _ => simpa using (fee X).property
    | grow Y he ht =>
      have ih := stageSum_bound hn fee k Y
        (Nat.lt_of_lt_of_le (grow_lt he ht) (Nat.le_of_lt_succ hx))
      dsimp only [Output.more]
      rw [Nat.succ_mul,add_comm]
      exact Nat.add_le_add ih (fee X).property
    | restart Y ht =>
      have ih := stageSum_bound hn fee k Y (Nat.lt_of_lt_of_le (restart_lt ht) (Nat.le_of_lt_succ hx))
      dsimp only [Output.more]
      rw [Nat.succ_mul,add_comm]
      exact Nat.add_le_add ih (fee X).property

def stagesFee (hn : 0 < N.dimension) (fee : N.Stage → Fee rate) : Fee (stageRate P * rate) :=
  ⟨_,(stageSum_bound hn fee _ (initial N hn) (rank_bound _)).trans
    (Nat.mul_le_mul_right _ (N.search_visits hn))⟩

end GI.FiniteAlgebra.Dispatch.Cost
