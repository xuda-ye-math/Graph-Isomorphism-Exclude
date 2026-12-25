module

public import GIReduce.Table.Subset.Cache
public import GIReduce.Table.Subset.One
public import GITheory.Table.Subset.Congruence

@[expose] public section

/-!
# Recursive matcher for all subsets up to a power of two

Split the row into a union. Complete the table of first-coordinate
pairs by solving the second-coordinate problems. One further pass
over that table enforces agreement of the element on all pairs.
-/

namespace GI.Tables.Subset

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling

variable {G X : Type*} [Group G] [DecidableEq X] [Fintype X]
  (ρ : RightAction G X) (d : Domain X) (s : List G) (c : Cells G (Finset X))

def subcells (p : Finset X × Finset X) : Cells G (Finset X) :=
  fun a b => c (p.1 ∪ a) (p.2 ∪ b)

def level : ℕ → Cells G (Finset X) → Plan G (Result G)
  | 0, e => one ρ d s e
  | m+1, e =>
    (saveAll (fun p => level m (subcells e p)) (choices d.points (2^m))).bind (level m)

variable (f : ∀ q : Pair G, q.Reply)

def Sound (m : ℕ) : Prop :=
  ∀ e, Good (meaning e) (2^m) →
    answers ((level ρ d s m e).run f) = Match ρ (meaning e) (2^m)

theorem saved_correct {m : ℕ} (ih : Sound ρ d s f m)
    (h : Good (meaning c) (2^(m+1))) :
    Agree (2^m) (meaning ((saveAll (fun p => level ρ d s m (subcells c p))
      (choices d.points (2^m))).run f)) (outer ρ (meaning c) (2^m)) := by
  intro i j hi hj
  rw [pow_succ'] at h
  have h1 := (mem_choices _ d.full).mpr hi
  have h2 := (mem_choices _ d.full).mpr hj
  rw [meaning,read_cell _ _ _ _ _ h1 h2]
  exact ih (subcells c (i,j)) (inner_good _ h hi hj)

theorem sound (hs : listGroup s = ⊤) (m : ℕ) : Sound ρ d s f m := by
  induction m with
  | zero =>
    intro e he
    rw [pow_zero] at he ⊢
    exact one_exact _ _ _ _ _ hs he
  | succ m ih =>
    intro e he
    have hc := saved_correct ρ d s e f ih he
    rw [pow_succ'] at he ⊢
    rw [level,Query.run_bind,ih _ (hc.good (outer_good ρ _ he)),hc.matches,grouping]

theorem level_short (m : ℕ) :
    GI.Position.BudgetTest.Short ((level ρ d s m c).run f) := by
  induction m generalizing c with
  | zero => exact one_short _ _ _ _ _
  | succ _ ih =>
    rw [level,Query.run_bind]
    exact ih _

end GI.Tables.Subset
