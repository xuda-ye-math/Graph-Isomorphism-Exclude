module

public import GIReduce.Graph.Controller.Boundary

@[expose] public section

/-!
# Degrees for separate components

A comparison only needs the two one-root breadth-first sweeps.
Closed component embeddings preserve each term, and disjoint unions
add the terms pointwise in the layer number.
-/

namespace GI.Graph

open SimpleGraph Sum

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

theorem ClosedRange.iso (f : G ≃g H) : ClosedRange G H f :=
  ⟨f.injective, fun _ _ => f.map_adj_iff, fun _ _ _ => f.surjective _⟩

theorem ClosedRange.component (c : G.ConnectedComponent) :
    ClosedRange c.toSimpleGraph G (fun x : c => x.val) := by
  refine ⟨Subtype.val_injective, fun _ _ => Iff.rfl, ?_⟩
  intro x y h
  exact ⟨⟨y,(ConnectedComponent.connectedComponentMk_eq_of_adj h).symm.trans x.property⟩, rfl⟩

theorem ClosedRange.left (G : SimpleGraph V) (H : SimpleGraph W) :
    ClosedRange G (G ⊕g H) inl := by
  refine ⟨inl_injective, fun _ _ => sum_adj_inl, ?_⟩
  rintro x (y | y) h
  · exact ⟨y,rfl⟩
  · contradiction

theorem ClosedRange.right (G : SimpleGraph V) (H : SimpleGraph W) :
    ClosedRange H (G ⊕g H) inr := by
  refine ⟨inr_injective, fun _ _ => sum_adj_inr, ?_⟩
  rintro x (y | y) h
  · contradiction
  · exact ⟨y,rfl⟩

theorem component_degree [Finite V] (c : G.ConnectedComponent) (a : c) (k : ℕ) :
    flagDegree G {a.val} k = flagDegree c.toSimpleGraph {a} k :=
  (ClosedRange.component c).degree a k

theorem sum_degree [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W)
    (a : V) (b : W) (k : ℕ) :
    flagDegree (G ⊕g H) (roots a b) k = flagDegree G {a} k + flagDegree H {b} k := by
  have er : roots a b = inl '' ({a} : Set V) ∪ inr '' ({b} : Set W) := by
    ext
    simp [roots,or_comm]
  have l := ClosedRange.left G H
  have r := ClosedRange.right G H
  rw [degree_boundary, degree_boundary, degree_boundary, er, explored_union,
    l.reached, r.reached, boundary_union, l.boundary, r.boundary]
  · exact Set.disjoint_image_inl_image_inr
  · rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ h
    contradiction

theorem saturated_degree [Finite V] (h : G.Connected) (a : V) {k : ℕ} (hk : Nat.card V ≤ k) :
    flagDegree G {a} k = Nat.card V := by
  have all : explored G {a} k = Set.univ := Set.eq_univ_of_forall fun x =>
    explored_of_reachable G {a} hk (Set.mem_singleton a) (h.preconnected x a)
  have none : crossing G Set.univ = ∅ := by ext; simp [crossing]
  rw [degree_boundary,all,boundarySize,none,Set.ncard_univ,Set.ncard_empty,Nat.add_zero]

end GI.Graph
