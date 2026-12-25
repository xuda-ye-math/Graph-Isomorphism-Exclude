module

public import GIReduce.Graph.Rooted.Rank

@[expose] public section

/-!
# Row-major coordinates

The inverse formulas use only addition, multiplication, subtraction,
comparison and bounded sums. They are total even for a grid of order zero.
-/

namespace GI.Graph.Rooted

def cell (n x y : ℕ) : ℕ := y + n*x

def row (n i : ℕ) : ℕ :=
  ∑ x ∈ Finset.range n, if i < n*(x+1) then (if i < n*x then 0 else x) else 0

def col (n i : ℕ) : ℕ := i - n*row n i

variable {n x y : ℕ}

theorem cell_lt (hx : x < n) (hy : y < n) : cell n x y < n*n := by
  exact (finProdFinEquiv (⟨x,hx⟩,⟨y,hy⟩)).isLt

theorem row_cell (hx : x < n) (hy : y < n) : row n (cell n x y) = x := by
  have lo : n*x ≤ cell n x y := Nat.le_add_left _ _
  have hi : cell n x y < n*(x+1) := by rw [cell,Nat.mul_succ]; omega
  unfold row
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_range.mpr hx)]
  · rw [ite_eq_left hi, ite_eq_right (not_lt.mpr lo)]
  · intro z _ ne
    rcases lt_or_gt_of_ne ne with hz | hz
    · exact ite_eq_right (not_lt.mpr ((Nat.mul_le_mul_left n hz).trans lo))
    · have h : cell n x y < n*z := hi.trans_le (Nat.mul_le_mul_left n hz)
      simp only [ite_eq_left h, ite_self]

theorem col_cell (hx : x < n) (hy : y < n) : col n (cell n x y) = y := by
  rw [col, row_cell hx hy, cell, Nat.add_sub_cancel]

theorem grid {i : ℕ} (hi : i < n*n) :
    row n i < n ∧ col n i < n ∧ cell n (row n i) (col n i) = i := by
  obtain ⟨⟨a,b⟩, e⟩ := finProdFinEquiv.surjective (⟨i,hi⟩ : Fin (n*n))
  have en : cell n a.val b.val = i := congrArg Fin.val e
  rw [← en, row_cell a.isLt b.isLt, col_cell a.isLt b.isLt]
  exact ⟨a.isLt, b.isLt, rfl⟩

/-- Pack two independently numbered carriers in consecutive intervals. -/
noncomputable def join {A B : Type} [Finite A] [Finite B]
    (a : A ≃ Fin (Nat.card A)) (b : B ≃ Fin (Nat.card B)) :
    A ⊕ B ≃ Fin (Nat.card (A ⊕ B)) :=
  ((a.sumCongr b).trans finSumFinEquiv).trans (finCongr Nat.card_sum.symm)

/-- Number ordered pairs using the same convention as the grid. -/
noncomputable def square {A : Type} [Finite A] (a : A ≃ Fin (Nat.card A)) :
    A × A ≃ Fin (Nat.card (A × A)) :=
  ((a.prodCongr a).trans finProdFinEquiv).trans (finCongr (by rw [Nat.card_prod]))

variable {A B : Type} [Finite A] [Finite B] (a : A ≃ Fin (Nat.card A))
    (b : B ≃ Fin (Nat.card B))

theorem join_left (x : A) : (join a b (.inl x)).val = (a x).val := rfl

theorem join_right (y : B) : (join a b (.inr y)).val = Nat.card A + (b y).val := rfl

theorem square_val (x y : A) :
    (square a (x,y)).val = cell (Nat.card A) (a x).val (a y).val := rfl

end GI.Graph.Rooted
