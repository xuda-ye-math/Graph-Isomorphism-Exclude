module

public import Isomorphism.Controller.Layer

@[expose] public section

/-!
# Width and call count under arbitrary compressed replies

A controller is allowed to see a different generating list at every
layer. Its estimates hold simultaneously at every width accepted by
the reference trace, even when the reference solver is uncompressed.
-/

namespace GI.Graph

open SimpleGraph

variable {d n : ℕ} {f g : StringSolver d} {V W : Type} [Finite V] [Finite W]

theorem collect_dominated {I : Type} {B : I → Type} (p : ∀ i, Plan d (B i))
    (xs : List I)
    (h : ∀ i, Dominated ((p i).requests g) ((p i).requests f)) :
    Dominated ((collect p xs).requests g) ((collect p xs).requests f) := by
  induction xs with
  | nil => exact .nil _
  | cons x xs ih =>
    simp only [collect, Query.requests_bind, Query.requests, List.append_nil]
    exact (h x).append ih

theorem batch_dominated {I : Type} [Finite I] {B : I → Type} (p : ∀ i, Plan d (B i))
    (h : ∀ i, Dominated ((p i).requests g) ((p i).requests f)) :
    Dominated ((batch p).requests g) ((batch p).requests f) := by
  simp only [batch, Query.requests_bind, Query.requests, List.append_nil]
  exact collect_dominated _ _ h

theorem connected_dominated {G : SimpleGraph V} {H : SimpleGraph W}
    (f : StringSolver d) (hg : Compressed g) (hd : 2 ≤ d)
    (hG : DegreeBound G d) (hH : DegreeBound H d)
    (cG : G.Connected) (cH : H.Connected) :
    Dominated ((connectedPlan hd hG hH cG cH).requests g)
      ((connectedPlan hd hG hH cG cH).requests f) := by
  unfold connectedPlan
  split
  · simp only [Query.requests_bind, Query.requests, List.append_nil]
    apply batch_dominated
    intro t
    simp only [rootedPlan, Query.requests_bind, Query.requests, List.append_nil]
    exact stage_dominated f hg _ _ _
  · exact .nil _

theorem graphPlan_dominated (f : StringSolver (max 5 d))
    {g : StringSolver (max 5 d)} (hg : Compressed g)
    (G H : SimpleGraph (Fin n)) (hG : DegreeBound G d) (hH : DegreeBound H d) :
    Dominated ((graphPlan G H hG hH).requests g)
      ((graphPlan G H hG hH).requests f) := by
  unfold graphPlan
  split
  · exact .nil _
  · simp only [isoPlan, Query.requests_bind, Query.requests, List.append_nil, tablePlan]
    apply batch_dominated
    intro i
    apply batch_dominated
    intro j
    exact connected_dominated f hg _ _ _ _ _

theorem Numberings.graph_dominated (e : Numberings (max 5 d))
    {f : StringSolver (max 5 d)} (hf : Compressed f)
    (G H : SimpleGraph (Fin n)) (hG : DegreeBound G d) (hH : DegreeBound H d) :
    Dominated (e.trace ((graphPlan G H hG hH).requests (e.solve f)))
      ((graphPlan G H hG hH).requests f) :=
  (e.dominated _).trans (graphPlan_dominated f (e.short hf) G H hG hH)

end GI.Graph
