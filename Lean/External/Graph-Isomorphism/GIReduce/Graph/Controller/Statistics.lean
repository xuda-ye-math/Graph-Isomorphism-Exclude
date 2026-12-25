module

public import GIReduce.Graph.Controller.Measure

@[expose] public section

/-!
# Integer data attached to the original vertex labels

Both statistics can be computed directly on the complete input graph.
No induced graph needs to be materialized.
-/

namespace GI.Graph.Search

variable {n : ℕ} {r : Rows n} {G : SimpleGraph (Fin n)}

def componentSize (r : Rows n) (a : Fin n) : ℕ := tally (marks r a n)
def score (r : Rows n) (a : Fin n) : ℕ := high r a (n+1)
def limit (n : ℕ) := n + n*n

theorem size_component (hr : Presents r G) (c : G.ConnectedComponent) (a : c) :
    componentSize r a.val = Nat.card c := by
  change tally (marks r a.val n) = Nat.card c.supp
  rw [Nat.card_coe_set_eq]
  apply tally_eq
  intro x
  rw [component_eq hr]
  have ha : G.connectedComponentMk a.val = c := a.property
  rw [ha]
  rfl

theorem score_component (hr : Presents r G) (c : G.ConnectedComponent) (a : c) :
    score r a.val = peak c.toSimpleGraph a := by
  rw [score,high_peak hr,component_peak c a]

theorem componentSize_bound (r : Rows n) (a : Fin n) : componentSize r a ≤ n := by
  simpa [componentSize] using tally_bound (marks r a n)

theorem score_bound (r : Rows n) (a : Fin n) : score r a ≤ limit n :=
  high_bound r a (n+1)

theorem size_le_score (hr : Presents r G) (a : Fin n) : componentSize r a ≤ score r a := by
  let c := G.connectedComponentMk a
  let x : c := ⟨a,rfl⟩
  change componentSize r x.val ≤ score r x.val
  rw [size_component hr c x,score_component hr c x]
  exact order_le_peak c.connected_toSimpleGraph x

end GI.Graph.Search
