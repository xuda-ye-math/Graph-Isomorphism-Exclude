module

public import GITheory.Graph.RootPair
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section

/-!
# Breadth-first layers from a set of roots

`explored` is defined by successive neighborhoods. The walk and distance
characterizations guard against the convention that the natural-valued
distance between disconnected vertices is zero.
-/

namespace GI.Graph

open SimpleGraph

variable {V W : Type*} (G : SimpleGraph V) (R : Set V)

/-- All vertices at distance at most the given radius from at least one root. -/
def explored : ℕ → Set V
  | 0 => R
  | k + 1 => explored k ∪ {y | ∃ x ∈ explored k, G.Adj x y}

@[simp] theorem explored_zero : explored G R 0 = R := rfl

theorem mem_explored_succ {k : ℕ} {y : V} :
    y ∈ explored G R (k + 1) ↔
    y ∈ explored G R k ∨ ∃ x ∈ explored G R k, G.Adj x y := Iff.rfl

theorem explored_succ (k : ℕ) : explored G R k ⊆ explored G R (k + 1) :=
  fun _ h => Or.inl h

theorem explored_mono : Monotone (explored G R) :=
  monotone_nat_of_le_succ (explored_succ G R)

theorem roots_subset (k : ℕ) : R ⊆ explored G R k :=
  explored_mono G R (Nat.zero_le k)

theorem mem_explored_iff_walk (x : V) (k : ℕ) :
    x ∈ explored G R k ↔ ∃ r ∈ R, ∃ p : G.Walk x r, p.length ≤ k := by
  induction k generalizing x with
  | zero =>
    constructor
    · exact fun hx => ⟨x, hx, .nil, le_rfl⟩
    · rintro ⟨r, hr, p, hp⟩
      exact (Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hp)).symm ▸ hr
  | succ k ih =>
    rw [mem_explored_succ]
    constructor
    · rintro (hx | ⟨y, hy, hyx⟩)
      · obtain ⟨r, hr, p, hp⟩ := (ih x).mp hx
        exact ⟨r, hr, p, hp.trans (Nat.le_succ _)⟩
      · obtain ⟨r, hr, p, hp⟩ := (ih y).mp hy
        exact ⟨r, hr, .cons hyx.symm p, Nat.succ_le_succ hp⟩
    · rintro ⟨r, hr, p, hp⟩
      cases p with
      | nil => exact Or.inl (roots_subset G R k hr)
      | @cons _ y _ h p =>
        exact Or.inr ⟨y, (ih y).mpr ⟨_, hr, p, Nat.le_of_succ_le_succ hp⟩, h.symm⟩

theorem mem_explored_iff_dist (x : V) (k : ℕ) :
    x ∈ explored G R k ↔ ∃ r ∈ R, G.Reachable x r ∧ G.dist x r ≤ k := by
  rw [mem_explored_iff_walk]
  constructor
  · rintro ⟨r, hr, p, hp⟩
    exact ⟨r, hr, p.reachable, (dist_le p).trans hp⟩
  · rintro ⟨r, hr, h, hd⟩
    obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
    exact ⟨r, hr, p, hp.le.trans hd⟩

/-- The original distance to the root set is unchanged in each explored graph.
This form gives equality of all sublevel sets through the current radius. -/
theorem explored_induce {j k : ℕ} (h : j ≤ k) (x : explored G R k) :
    x ∈ explored (G.induce (explored G R k)) {z | z.val ∈ R} j ↔ x.val ∈ explored G R j := by
  induction j generalizing x with
  | zero => exact Iff.rfl
  | succ j ih =>
    have hj : j ≤ k := Nat.le_of_succ_le h
    rw [mem_explored_succ, mem_explored_succ, ih hj]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨y, hy, hyx⟩
      exact ⟨y.val, (ih hj y).mp hy, hyx⟩
    · rintro ⟨y, hy, hyx⟩
      exact ⟨⟨y, explored_mono G R hj hy⟩, (ih hj _).mpr hy, hyx⟩

/-- Any rooted isomorphism preserves all breadth-first layers. -/
theorem iso_explored {H : SimpleGraph W} (S : Set W) (f : G ≃g H)
    (hf : ∀ x, f x ∈ S ↔ x ∈ R) (k : ℕ) (x : V) :
    f x ∈ explored H S k ↔ x ∈ explored G R k := by
  induction k generalizing x with
  | zero => exact hf x
  | succ k ih =>
    rw [mem_explored_succ, mem_explored_succ, ih]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨z, rfl⟩ := f.surjective y
      exact ⟨z, (ih z).mp hy, f.map_adj_iff.mp hyx⟩
    · rintro ⟨y, hy, hyx⟩
      exact ⟨f y, (ih y).mpr hy, f.map_adj_iff.mpr hyx⟩

theorem iso_preserves_earlier {j k : ℕ} (h : j ≤ k)
    (f : G.induce (explored G R k) ≃g G.induce (explored G R k))
    (hf : ∀ x, (f x).val ∈ R ↔ x.val ∈ R) (x : explored G R k) :
    (f x).val ∈ explored G R j ↔ x.val ∈ explored G R j := by
  rw [← explored_induce G R h, ← explored_induce G R h]
  exact iso_explored _ _ _ f hf j x

/-- The vertices added by a single expansion. -/
def frontier (k : ℕ) : Set V := explored G R (k + 1) \ explored G R k

theorem mem_frontier_iff (y : V) (k : ℕ) :
    y ∈ frontier G R k ↔ y ∉ explored G R k ∧ ∃ a ∈ explored G R k, G.Adj a y := by
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨h', ((mem_explored_succ G R).mp h).resolve_left h'⟩
  · rintro ⟨h', h⟩
    exact ⟨Or.inr h, h'⟩

/-- No new vertices can occur after an empty layer. -/
theorem explored_stable {k : ℕ} (h : frontier G R k = ∅) (m : ℕ) :
    explored G R (k + m) = explored G R k := by
  have step : explored G R (k + 1) = explored G R k := by
    rw [← Set.union_sdiff_cancel (explored_succ G R k)]
    change explored G R k ∪ frontier G R k = _
    rw [h, Set.union_empty]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.add_succ, explored, ih]
    exact step

theorem explored_of_reachable [Finite V] {k : ℕ} (hk : Nat.card V ≤ k)
    {x r : V} (hr : r ∈ R) (h : G.Reachable x r) : x ∈ explored G R k := by
  let := Fintype.ofFinite V
  obtain ⟨p, hp⟩ := h.exists_isPath
  rw [Nat.card_eq_fintype_card] at hk
  exact (mem_explored_iff_walk G R _ _).mpr ⟨r, hr, p, hp.length_lt.le.trans hk⟩

/-- The two components are both exhausted after a number of layers bounded
by the larger side's order. -/
theorem explored_roots_eq_univ [Finite V] [Finite W] (H : SimpleGraph W)
    (r : V) (s : W) (hG : G.Preconnected) (hH : H.Preconnected) {k : ℕ}
    (hkG : Nat.card V ≤ k) (hkH : Nat.card W ≤ k) :
    explored (G ⊕g H) (roots r s) k = Set.univ := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card] at hkG hkH
  apply Set.eq_univ_of_forall
  rintro (x | y)
  · obtain ⟨p, hp⟩ := (hG x r).exists_isPath
    exact (mem_explored_iff_walk _ _ _ _).mpr
      ⟨.inl r, by simp [roots], p.map Embedding.sumInl.toHom,
        (Walk.length_map _ _).le.trans (hp.length_lt.le.trans hkG)⟩
  · obtain ⟨p, hp⟩ := (hH y s).exists_isPath
    exact (mem_explored_iff_walk _ _ _ _).mpr
      ⟨.inr s, by simp [roots], p.map Embedding.sumInr.toHom,
        (Walk.length_map _ _).le.trans (hp.length_lt.le.trans hkH)⟩

end GI.Graph
