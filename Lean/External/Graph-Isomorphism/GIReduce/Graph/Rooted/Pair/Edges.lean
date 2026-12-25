module

public import GIReduce.Graph.Rooted.Pair.Label
public import GIReduce.Graph.Controller.Sum

@[expose] public section

/-!
# Testing adjacency in the two original matrices

Rows and columns in different halves cannot be adjacent. A neighbor
found in an original matrix stays in the chosen component, so each
selected row is exact even at positions outside the two components.
-/

namespace GI.Graph.Rooted.Pair

open SimpleGraph

def edges (n : ℕ) (g h : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ :=
  if j < n+n then
    if i < n then (if j < n then g i j else 0)
    else if i < n+n then (if j < n then 0 else h (i-n) (j-n)) else 0
  else 0

variable {n : ℕ} {g h : ℕ → ℕ → ℕ} {G H : SimpleGraph (Fin n)}

theorem edges_left (i j : Fin n) : edges n g h i.val j.val = g i.val j.val := by
  simp [edges, i.isLt, j.isLt, j.isLt.trans_le (Nat.le_add_right n n)]

theorem edges_right (i j : Fin n) :
    edges n g h (n+i.val) (n+j.val) = h i.val j.val := by
  simp [edges, i.isLt, j.isLt]

theorem edges_iff (hg : ∀ i j : Fin n, g i.val j.val = 1 ↔ G.Adj i j)
    (hh : ∀ i j : Fin n, h i.val j.val = 1 ↔ H.Adj i j)
    (a b : Fin n) (v : V G H a b) (j : ℕ) (hj : j < n+n) :
    edges n g h (label G H a b v) j = 1 ↔
      ∃ u, (U G H a b).Adj v u ∧ label G H a b u = j := by
  constructor
  · intro he
    cases v with
    | inl x =>
      have hx := x.val.isLt
      rw [label_left, edges, ite_eq_left hj, ite_eq_left hx] at he
      split at he
      · rename_i lt
        have ha := (hg x.val ⟨j,lt⟩).mp he
        obtain ⟨y, hy⟩ := (ClosedRange.component (At G a)).closed x _ ha
        refine ⟨.inl y, ?_, congrArg Fin.val hy⟩
        change G.Adj x.val y.val
        rwa [hy]
      contradiction
    | inr x =>
      rw [label_right, edges, ite_eq_left hj, ite_eq_right (not_lt.mpr (Nat.le_add_right _ _)),
        ite_eq_left (Nat.add_lt_add_left x.val.isLt _), Nat.add_sub_cancel_left] at he
      split at he
      · contradiction
      rename_i hge
      have ha := (hh x.val ⟨j-n, by omega⟩).mp he
      obtain ⟨y, hy⟩ := (ClosedRange.component (At H b)).closed x _ ha
      refine ⟨.inr y, ?_, ?_⟩
      · change H.Adj x.val y.val
        rwa [hy]
      · rw [label_right, hy]
        exact Nat.add_sub_of_le (not_lt.mp hge)
  · rintro ⟨u, hu, rfl⟩
    rcases v with x | x <;> rcases u with y | y
    · rw [label_left, label_left, edges_left]
      exact (hg _ _).mpr hu
    · contradiction
    · contradiction
    · rw [label_right, label_right, edges_right]
      exact (hh _ _).mpr hu

end GI.Graph.Rooted.Pair
