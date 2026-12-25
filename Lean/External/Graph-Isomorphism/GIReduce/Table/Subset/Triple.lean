module

public import GIReduce.Table.Subset.Solver

@[expose] public section

/-!
# Three subset coordinates on the same point set

All first-coordinate pairs can be materialized with at most 4^n
entries. Applying the product rule twice gives a single exponential
in n, including every intersection at the leaves.
-/

namespace GI.Tables.Subset

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling

variable {G X : Type*} [Group G] [DecidableEq X] [Fintype X]
  (ρ : RightAction G X) (d : Domain X) (s : List G) (hs : listGroup s = ⊤)

def allSets : List (Finset X) := choices d.points (Fintype.card X)

theorem allSets_mem (i : Finset X) : i ∈ allSets d :=
  (mem_choices d.points d.full).mpr i.card_le_univ

theorem allSets_length : (allSets d).length ≤ 2^Fintype.card X := by
  have hn : (allSets d).Nodup := choices_nodup d.distinct _
  exact hn.length_le_card.trans_eq Fintype.card_finset

def pairSolver : Solver ((action ρ).prod (action ρ)) :=
  (subsets ρ d s hs).prod (subsets ρ d s hs) (allSets d) (allSets_mem d)

def tripleSolver : Solver ((action ρ).prod ((action ρ).prod (action ρ))) :=
  (subsets ρ d s hs).prod (pairSolver ρ d s hs) (allSets d) (allSets_mem d)

theorem product_bound {n m b a k : ℕ}
    (hm : m ≤ 2^n) (hb : b ≤ 2^k) (ha : a ≤ 2^k) :
    m^2 * b + a ≤ 2^(2*n + k+1) := by
  have h : m^2 ≤ 2^(2*n) := by rw [Nat.mul_comm, pow_mul]; exact Nat.pow_le_pow_left hm _
  have he : k ≤ 2*n+k := Nat.le_add_left _ _
  rw [pow_succ 2,Nat.mul_two]
  refine Nat.add_le_add ?_ (ha.trans (Nat.pow_le_pow_right (by decide) he))
  rw [pow_add]
  exact Nat.mul_le_mul h hb

theorem pair_bound : (pairSolver ρ d s hs).bound ≤ 2^(22*Fintype.card X+8) := by
  have h := product_bound (allSets_length d) (le_refl (2^(20*Fintype.card X+7)))
    (le_refl _)
  exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem triple_bound : (tripleSolver ρ d s hs).bound ≤ 2^(24*Fintype.card X+9) := by
  have h := product_bound (allSets_length d) (pair_bound ρ d s hs)
    (show 2^(20*Fintype.card X+7) ≤ 2^(22*Fintype.card X+8) from
      Nat.pow_le_pow_right (by decide) (by omega))
  exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))

end GI.Tables.Subset
