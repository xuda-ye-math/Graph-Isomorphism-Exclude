module

public import GIReduce.Algebra.Finite.Cost.Bounds.Inspection
public import GIReduce.Algebra.Finite.Cost.Effective

@[expose] public section

/-!
# Summing inspection charges over the computed search

The control steps are the actual stage decisions, so the data size in
each new inspection is bounded by that stage's compressed generator
list. We count only the row programs for algebra generation and
inspection in this sum.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost

open Module RowProgram
open scoped IsMulCommutative

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] {N : Frame.{u,v} p P}
    {h : ℕ} {c : Capacity P}

def simpleCost (N : Frame.{u,v} p P) (ha : N.Abelian) :=
  let _ := N.commutes ha
  let d := N.action.opCoordinates N.gens N.coords N.generated
  units (algebra N.action N.gens N.coords) + ((inspect N.coords d).requests pair).length

theorem simple_bound (e : Fits c N h) (ha : N.Abelian) :
    simpleCost N ha ≤ inspectLimit p c.b c.g := by
  let _ := N.commutes ha
  let _ := N.finite_operators
  let d := N.action.opCoordinates N.gens N.coords N.generated
  let _ := d.decEq
  have h₁ := algebra_units N.action N.gens N.coords
  have h₂ := (inspect_spec N.coords d).2
  have hl := N.action.opCoordinates_length N.gens N.coords N.generated
  rw [hl.2] at h₂
  exact (Nat.add_le_add h₁ h₂).trans
    (inspect_bound p c.b c.g ((le_max_left _ _).trans e.width)
      ((le_max_right _ _).trans e.width) e.pairCount
      (hl.1.trans (Nat.succ_le_succ e.pairCount)) e.count)

variable [DecidableEq P] (hn : 0 < N.dimension)

open Frame.Stage in
def searchCost : ∀ (k : ℕ) (X : N.Stage), X.rank < k → ℕ
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | k+1, X, h =>
    stageCost N X.a X.commutes +
      match X.step hn with
      | .done _ => 0
      | .grow Y he ht =>
        searchCost k Y (Nat.lt_of_lt_of_le (grow_lt he ht) (Nat.le_of_lt_succ h))
      | .restart Y ht =>
        searchCost k Y (Nat.lt_of_lt_of_le (restart_lt ht) (Nat.le_of_lt_succ h))

open Frame.Stage in
theorem searchCost_bound (e : Fits c N h) :
    ∀ (k : ℕ) (X : N.Stage) (hx : X.rank < k),
    searchCost hn k X hx ≤ (run hn k X hx).visits * inspectLimit p c.b c.g
  | 0, _, hx => False.elim (Nat.not_lt_zero _ hx)
  | k+1, X, hx => by
    have hb := stage_bound N X.a X.commutes e (X.lenA.trans e.degree)
    rw [searchCost,run]
    cases X.step hn with
    | done _ => simpa using hb
    | grow Y he ht =>
      have ih := searchCost_bound e k Y (Nat.lt_of_lt_of_le (grow_lt he ht) (Nat.le_of_lt_succ hx))
      dsimp only [Output.more]
      rw [Nat.succ_mul,add_comm]
      exact Nat.add_le_add ih hb
    | restart Y ht =>
      have ih := searchCost_bound e k Y (Nat.lt_of_lt_of_le (restart_lt ht) (Nat.le_of_lt_succ hx))
      dsimp only [Output.more]
      rw [Nat.succ_mul,add_comm]
      exact Nat.add_le_add ih hb

def mainCost := searchCost hn _ (Frame.Stage.initial N hn) (Frame.Stage.rank_bound _)

theorem main_bound (e : Fits c N h) :
    mainCost hn ≤ stageRate P * inspectLimit p c.b c.g :=
  (searchCost_bound hn e _ _ _).trans (Nat.mul_le_mul_right _ (N.search_visits hn))

end GI.FiniteAlgebra.Dispatch.Cost
