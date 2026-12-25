module

public import GIReduce.Graph.Rooted.Pair.Edges
public import GIMachine.Graph.Rooted.Matrix.Fields

@[expose] public section

/-!
# Reading the ambient picture from three machine words

The mask is stored without a header. Each original adjacency word
is read in row-major order. Range tests extend the represented
picture by zero outside the two input intervals.
-/

namespace GI.Graph.Rooted.Pair

open GI.RAM.Formula GI.RAM.GraphControl.Rooted

def readEdge (n : ℕ) (g : Bits) (i j : ℕ) := if field g (i*n+j) = 1 then 1 else 0

def picture (n : ℕ) (g h m : Bits) : Picture where
  order := n+n
  old i := if i < n+n then field m i else 0
  adj := edges n (readEdge n g) (readEdge n h)

theorem adj_bit (n : ℕ) (g h m : Bits) (i j : ℕ) :
    (picture n g h m).adj i j = 0 ∨ (picture n g h m).adj i j = 1 := by
  simp only [picture, edges, readEdge]
  split_ifs <;> simp

theorem next_outside (n : ℕ) (g h m : Bits) (i : ℕ) (hi : n+n ≤ i) :
    (picture n g h m).next.old i = 0 := by
  simp [Picture.next, Picture.parents, Domain.size, Domain.rank, picture, edges, not_lt.mpr hi]

variable {n : ℕ} (G H : SimpleGraph (Fin n))

noncomputable abbrev view (m : Bits) := picture n (matrix G) (matrix H) m

theorem readEdge_matrix (i j : Fin n) :
    readEdge n (matrix G) i.val j.val = 1 ↔ G.Adj i j := by
  rw [readEdge, matrix_field]
  by_cases h : G.Adj i j <;> simp [bit, h]

theorem view_edge (a b : Fin n) (m : Bits) (v : V G H a b) (j : ℕ) (hj : j < n+n) :
    (view G H m).adj (label G H a b v) j = 1 ↔
      ∃ u, (U G H a b).Adj v u ∧ label G H a b u = j :=
  edges_iff (readEdge_matrix G) (readEdge_matrix H) a b v j hj

theorem view_color (a b : Fin n) (m : Bits) (v u : V G H a b) :
    (view G H m).adj (label G H a b v) (label G H a b u) = bit ((U G H a b).Adj v u) := by
  have he := view_edge G H a b m v _ (label_lt G H a b u)
  have hi : (view G H m).adj (label G H a b v) (label G H a b u) = 1 ↔
      (U G H a b).Adj v u := he.trans
    ⟨by rintro ⟨x, hx, hx'⟩; exact label_injective G H a b hx' ▸ hx, fun h => ⟨_, h, rfl⟩⟩
  unfold bit
  split
  · exact hi.mpr ‹_›
  · exact (adj_bit _ _ _ _ _ _).resolve_right (hi.not.mpr ‹_›)

end GI.Graph.Rooted.Pair
