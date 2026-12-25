module

public import GIReduce.Table.Subset.Solve
public import GITheory.Table.Subset.Product

@[expose] public section

/-!
# Composable intersection solvers

The bound counts requests for every service, including repeated visits.
The generator limit on a nonempty output is independent of table size.
-/

namespace GI.Tables.Subset

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling

variable {G X : Type*} [Group G]

open GI.Position.BudgetTest

structure Solver (ρ : RightAction G X) where
  run : Cells G X → Plan G (Result G)
  bound : ℕ
  exact : ∀ c, Rectangle (meaning c) → ∀ f, answers ((run c).run f) = Matches ρ (meaning c)
  count : ∀ c f, ((run c).requests f).length ≤ bound
  short : ∀ c f, Short ((run c).run f)

def subsets [Fintype X] [DecidableEq X] (ρ : RightAction G X) (d : Domain X) (s : List G)
    (hs : listGroup s = ⊤) : Solver (action ρ) where
  run := solve ρ d s
  bound := 2^(20*Fintype.card X+7)
  exact c hc f := solve_exact ρ d s c f hs hc
  count c f := solve_count ρ d s c f
  short c f := solve_short ρ d s c f

namespace Solver

variable {Y : Type*} {ρ : RightAction G X} {σ : RightAction G Y}
    (S : Solver ρ) (T : Solver σ) [DecidableEq X] (xs : List X)

def innerPlan (c : Cells G (X × Y)) (p : X × X) :=
  T.run fun a b => c (p.1,a) (p.2,b)

theorem innerExact (hx : ∀ x, x ∈ xs) (c : Cells G (X × Y))
    (hc : Rectangle (meaning c)) (f : ∀ q : Pair G, q.Reply) :
    meaning ((saveAll (T.innerPlan c) xs).run f) = grouped σ (meaning c) := by
  funext i j
  rw [meaning,read_cell _ _ _ _ _ (hx _) (hx _)]
  exact T.exact _ (part_rectangle _ hc i j) f

def prod (hx : ∀ x, x ∈ xs) : Solver (ρ.prod σ) where
  run c := (saveAll (T.innerPlan c) xs).bind S.run
  bound := xs.length^2*T.bound + S.bound
  exact c hc f := by
    have h := T.innerExact xs hx c hc f
    have h' := grouped_rectangle σ _ hc
    rw [← h] at h'
    rw [Query.run_bind,S.exact _ h',h,product_matches]
  count c f := by
    rw [Query.requests_bind,List.length_append]
    exact Nat.add_le_add (save_count _ _ _ (fun _ => T.count _ _)) (S.count _ _)
  short c f := by rw [Query.run_bind]; exact S.short _ _

end Solver
end GI.Tables.Subset
