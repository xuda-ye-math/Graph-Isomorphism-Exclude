module

public import GITheory.Table.Subset.One
public import GIReduce.Table.Subset.BisectCount

@[expose] public section

/-!
# Bottom level of the subset table solver
-/

namespace GI.Tables.Subset

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling

variable {G X : Type*} [Group G] [DecidableEq X] [Fintype X]
  (ρ : RightAction G X) (d : Domain X) (s : List G) (c : Cells G (Finset X))

def pointCells : Cells G X := fun i j => c {i} {j}

def one : Plan G (Result G) :=
  (bisect ρ d s (pointCells c) (Fintype.card X+1) Finset.univ Finset.univ).bind
    (meet (c ∅ ∅))

variable (f : ∀ q : Pair G, q.Reply)

theorem one_exact (hs : listGroup s = ⊤) (hc : Good (meaning c) 1) :
    answers ((one ρ d s c).run f) = Match ρ (meaning c) 1 := by
  rw [one,Query.run_bind,meet_exact,match_one,
    bisect_exact ρ d s (pointCells c) f hs (singles_rectangle _ hc) _ _ _ (by simp)]
  rfl

theorem one_count :
    ((one ρ d s c).requests f).length ≤ 2^(5*Fintype.card X + 1) := by
  have h := bisect_count ρ d s (pointCells c) f (Fintype.card X+1) Finset.univ Finset.univ
  rw [Bound,Finset.card_univ] at h
  rw [one,Query.requests_bind,List.length_append,pow_succ]
  refine (Nat.add_le_add h (meet_count _ _ _)).trans ?_
  have : 0 < 2^(5*Fintype.card X) := by positivity
  omega

theorem one_short :
    GI.Position.BudgetTest.Short ((one ρ d s c).run f) := by
  rw [one,Query.run_bind]
  exact meet_short _ _ _

end GI.Tables.Subset
