module

public import GIReduce.Graph.Controller.Widths

@[expose] public section

/-!
# Exact width needed for one comparison

The largest vertex-and-flag degree and the order of the disjoint
union suffice. Both are necessary because the final enlarged stage
contains every vertex.
-/

noncomputable section

namespace GI.Graph

open SimpleGraph

variable {d w : ℕ} {V W : Type} [Finite V] [Finite W]
  {G : SimpleGraph V} {H : SimpleGraph W} {f : StringSolver d}

/-- Maximum over the layers actually visited by the rooted comparison. -/
def stageWidth (G : SimpleGraph V) (H : SimpleGraph W) (r : V) (t : W) : ℕ :=
  max (Nat.card (V ⊕ W))
    ((Finset.range (max (Nat.card V) (Nat.card W))).sup fun j =>
      flagDegree (G ⊕g H) (roots r t) j)

omit [Finite V] [Finite W] in
theorem stageWidth_le (r : V) (t : W) :
    stageWidth G H r t ≤ w ↔ Nat.card (V ⊕ W) ≤ w ∧
      ∀ j < max (Nat.card V) (Nat.card W), flagDegree (G ⊕g H) (roots r t) j ≤ w := by
  simp only [stageWidth, max_le_iff, Finset.sup_le_iff, Finset.mem_range]

theorem rooted_width_lower (hd : 2 ≤ d) (hG : DegreeBound G d) (hH : DegreeBound H d)
    (cG : G.Connected) (cH : H.Connected) (r : V) (t : W)
    (hs : ∀ q ∈ (rootedPlan hd hG hH cG cH r t).requests f, Fits w q) :
    stageWidth G H r t ≤ w := by
  rw [rootedPlan, Query.requests_bind, Query.requests, List.append_nil] at hs
  obtain ⟨hflags, hvertices⟩ := stage_degrees _ _ _ hs
  have pos : 0 < max (Nat.card V) (Nat.card W) := by
    let := cG.nonempty
    exact lt_of_lt_of_le Nat.card_pos (le_max_left _ _)
  specialize hvertices pos
  rw [explored_roots_eq_univ G H r t cG.preconnected cH.preconnected
    (le_max_left _ _) (le_max_right _ _), Set.ncard_univ] at hvertices
  exact (stageWidth_le r t).mpr ⟨hvertices,hflags⟩

theorem rooted_width_upper (hf : Compressed f) (hd : 2 ≤ d)
    (hG : DegreeBound G d) (hH : DegreeBound H d)
    (cG : G.Connected) (cH : H.Connected) (r : V) (t : W)
    (hs : stageWidth G H r t ≤ w) :
    ∀ q ∈ (rootedPlan hd hG hH cG cH r t).requests f, Fits w q := by
  rw [rootedPlan, Query.requests_bind, Query.requests, List.append_nil]
  obtain ⟨hv,ha⟩ := (stageWidth_le r t).mp hs
  have hw : 2 ≤ w := (roots_ncard r t).ge.trans ((Set.ncard_le_card _).trans hv)
  exact (stage_within hf hw hv (roots_ncard r t).le _ _ _ ha).1

theorem rooted_width_iff (hf : Compressed f) (hd : 2 ≤ d)
    (hG : DegreeBound G d) (hH : DegreeBound H d)
    (cG : G.Connected) (cH : H.Connected) (r : V) (t : W) :
    (∀ q ∈ (rootedPlan hd hG hH cG cH r t).requests f, Fits w q) ↔
    stageWidth G H r t ≤ w :=
  ⟨rooted_width_lower hd hG hH cG cH r t, rooted_width_upper hf hd hG hH cG cH r t⟩

/-- A score for a first root that depends on no group operations. -/
def rootScore (G : SimpleGraph V) (H : SimpleGraph W) (r : V) : ℕ :=
  letI := Fintype.ofFinite W
  Finset.univ.sup (stageWidth G H r)

omit [Finite V] in
theorem rootScore_le (r : V) : rootScore G H r ≤ w ↔ ∀ t, stageWidth G H r t ≤ w := by
  simp [rootScore, Finset.sup_le_iff]

theorem score_minimizer (cG : G.Connected) (H : SimpleGraph W) :
    ∃ r, ∀ a, rootScore G H r ≤ rootScore G H a := by
  let := Fintype.ofFinite V
  let := cG.nonempty
  obtain ⟨r, _, h⟩ := Finset.exists_min_image Finset.univ (rootScore G H) Finset.univ_nonempty
  exact ⟨r, fun a => h a (Finset.mem_univ _)⟩

end GI.Graph
