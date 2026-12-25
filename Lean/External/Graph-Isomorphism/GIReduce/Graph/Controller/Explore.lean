module

public import GIModel.Encoding
public import GITheory.Graph.Layers

@[expose] public section

/-!
# Breadth-first search on supplied row lists

The recurrence is computable using only membership tests in the rows.
Each stage has one bit per vertex, including isolated vertices.
-/

namespace GI.Graph.Search

variable {n : ℕ} {r : Rows n} {G : SimpleGraph (Fin n)}

abbrev Mask (n : ℕ) := Fin n → Bool

def seed (a i : Fin n) : Bool := decide (a = i)

def unused (r : Rows n) (m : Mask n) (y x : Fin n) : Prop :=
  (m x && decide (y ∈ r x)) = false

instance (r : Rows n) (m : Mask n) (y : Fin n) : DecidablePred (unused r m y) := by
  intro x
  unfold unused
  infer_instance

def grow (r : Rows n) (m : Mask n) (y : Fin n) : Bool :=
  m y || !decide (∀ x, unused r m y x)

def marks (r : Rows n) (a : Fin n) : ℕ → Mask n
  | 0 => seed a
  | k+1 => grow r (marks r a k)

theorem grow_iff (m : Mask n) (y : Fin n) :
    grow r m y = true ↔ m y = true ∨ ∃ x, m x = true ∧ y ∈ r x := by
  simp [grow, unused]

theorem marks_iff (hr : Presents r G) (a x : Fin n) (k : ℕ) :
    marks r a k x = true ↔ x ∈ explored G {a} k := by
  induction k generalizing x with
  | zero => simp [marks, seed, eq_comm]
  | succ k ih =>
    simp only [marks, grow_iff, mem_explored_succ, ih, fun i => (hr i).2]

theorem component_iff (hr : Presents r G) (a x : Fin n) :
    marks r a n x = true ↔ G.Reachable x a := by
  rw [marks_iff hr]
  constructor
  · intro hx
    obtain ⟨y,hy,p,_⟩ := (mem_explored_iff_walk ..).mp hx
    rw [Set.mem_singleton_iff] at hy
    exact hy ▸ p.reachable
  · exact explored_of_reachable G {a} (by simp) (Set.mem_singleton a)

theorem component_eq (hr : Presents r G) (a x : Fin n) :
    marks r a n x = true ↔ G.connectedComponentMk x = G.connectedComponentMk a := by
  rw [component_iff hr, SimpleGraph.ConnectedComponent.eq]

end GI.Graph.Search
