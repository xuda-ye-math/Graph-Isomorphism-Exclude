module

public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.Ring.Nat

@[expose] public section

/-!
# A tree with nonuniform branching

For each occurrence in the child list, its budget times the actual
length must fit within the parent budget. The same child may occur
more than once. This bound does not require a uniform depth or a
uniform branching factor across siblings.
-/

namespace GI.Selection

variable {X : Type*}

structure Tree (X : Type*) where
  rank : X → ℕ
  next : X → List X
  smaller : ∀ x, ∀ y ∈ next x, rank y < rank x

namespace Tree

variable (T : Tree X) (work bank : X → ℕ)

def total (x : X) : ℕ := work x + ((T.next x).attach.map fun y => total y.val).sum
termination_by T.rank x
decreasing_by exact T.smaller x y.val y.property

theorem unfold_total (x : X) :
    T.total work x = work x + ((T.next x).map (T.total work)).sum := by
  rw [total,List.attach_map_val]

theorem share (l : List ℕ) (m : ℕ) (h : ∀ a ∈ l, l.length * a ≤ m) : l.sum ≤ m := by
  have hu : ∀ a ∈ l, a ≤ m / l.length := by
    intro a ha
    have hp : 0 < l.length := List.length_pos_iff.mpr (List.ne_nil_of_mem ha)
    exact (Nat.le_div_iff_mul_le hp).mpr ((Nat.mul_comm a _).le.trans (h a ha))
  have hsum := List.sum_le_length_nsmul l _ hu
  change l.sum ≤ l.length * (m / l.length) at hsum
  exact hsum.trans (Nat.mul_div_le _ _)

variable {C : ℕ}

theorem bound (pos : ∀ x, 0 < bank x)
    (step : ∀ x, ∀ y ∈ T.next x, (T.next x).length * bank y ≤ bank x)
    (hw : ∀ x, work x ≤ C) (x : X) :
    T.total work x ≤ (T.rank x+1) * bank x * C := by
  rw [unfold_total]
  have hs : ((T.next x).map (T.total work)).sum ≤ T.rank x * bank x * C := by
    apply share
    intro a ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    rw [List.length_map]
    have ih := bound pos step hw y
    refine (Nat.mul_le_mul_left _ ih).trans ?_
    rw [← mul_assoc,← mul_assoc,mul_comm _ (T.rank y+1),mul_assoc (T.rank y+1)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (T.smaller x y hy) (step x y hy))
  rw [Nat.succ_mul,add_mul,add_comm _ (bank x * C)]
  exact Nat.add_le_add ((hw x).trans (Nat.le_mul_of_pos_left _ (pos x))) hs
termination_by T.rank x
decreasing_by exact T.smaller _ _ hy

end Tree
end GI.Selection
