module

public import GITheory.Vector.Recursion.Tree

@[expose] public section

/-!
# Comparing the total costs of two traversals of the same tree

The inequality is local. Occurrences are counted with multiplicity,
including repeated calls to the same state.
-/

namespace GI.Selection

variable {X : Type*}

theorem sum_le_scaled (f g : X → ℕ) (c : ℕ) (h : ∀ x, f x ≤ g x*c) (xs : List X) :
    (xs.map f).sum ≤ (xs.map g).sum*c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.add_mul]
    exact Nat.add_le_add (h x) ih

theorem Tree.total_le_scaled (T : Tree X) (f g : X → ℕ) (c : ℕ) (h : ∀ x, f x ≤ g x*c)
    (x : X) : T.total f x ≤ T.total g x*c := by
  rw [Tree.total,Tree.total,Nat.add_mul]
  refine Nat.add_le_add (h x) (sum_le_scaled _ _ c ?_ _)
  intro y
  exact T.total_le_scaled f g c h y.val
termination_by T.rank x
decreasing_by exact T.smaller x y.val y.property

theorem sum_le_count (f : X → ℕ) (c : ℕ) (h : ∀ x, f x ≤ c) (xs : List X) :
    (xs.map f).sum ≤ xs.length*c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ c]
    exact Nat.add_le_add (h x) ih

end GI.Selection
