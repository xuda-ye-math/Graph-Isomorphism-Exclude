module

public import GIReduce.Graph.Flags

@[expose] public section

/-!
# Sizes along the actual graph request trace

The mathematical decision proof allows arbitrarily long generating lists.
For the size estimate, require responses compressed relative to the
faithful permutation degree. No bound uses faithfulness of the action on
string positions.
-/

noncomputable section

namespace GI.Graph

variable {d : ℕ}

/-- The faithful representation, positions, generators and colors are measured separately. -/
structure Fits (w : ℕ) (q : Request d) : Prop where
  degree : Nat.card q.P ≤ w
  positions : Nat.card q.X ≤ w * w
  listLength : q.generators.elems.length ≤ w * w + w * w
  color : ∀ x, q.string x ≤ w

def Compressed (solver : StringSolver d) : Prop :=
  ∀ q : Request d, (solver q).elems.length ≤ Nat.card q.P * Nat.card q.P

theorem Compressed.reply {solver : StringSolver d} (hs : Compressed solver)
    {q : Request d} {w : ℕ} (h : Fits w q) : (solver q).elems.length ≤ w * w :=
  (hs q).trans (Nat.mul_le_mul h.degree h.degree)

theorem bit_le (P : Prop) : bit P ≤ 1 := by
  classical
  unfold bit
  split <;> decide

/-- A uniform bound with room for old vertices, flags and the two roots. -/
def width (n : ℕ) := (n+n) + (n+n) * (n+n) + 2

theorem two_le_width (n : ℕ) : 2 ≤ width n := by unfold width; omega
theorem one_le_width (n : ℕ) : 1 ≤ width n := le_trans (by decide) (two_le_width n)
theorem width_le_square (n : ℕ) : width n ≤ width n * width n :=
  Nat.le_mul_of_pos_right _ (one_le_width n)

variable {V : Type} [Finite V] {G : SimpleGraph V} {R : Set V} {k n : ℕ}
  {K : Subgroup (Equiv.Perm (explored G R k))}

omit [Finite V] in
theorem vertices_le (hV : Nat.card V ≤ n+n) : Nat.card V ≤ width n := by
  unfold width
  omega

theorem flags_le_width (hV : Nat.card V ≤ n+n) : Nat.card (Flag G R k) ≤ width n := by
  refine flag_card_le.trans ((Nat.mul_le_mul hV hV).trans ?_)
  unfold width
  omega

theorem pair_degree_le (hV : Nat.card V ≤ n+n) :
    Nat.card ((explored G R k) ⊕ (frontier G R k)) ≤ width n := by
  rw [Nat.card_congr (partition G R k), Nat.card_coe_set_eq]
  exact (Set.ncard_le_card _).trans (vertices_le hV)

theorem endpoint_fits (hV : Nat.card V ≤ n+n) (h : GammaHat d (liftGroup K))
    (hK : K ≤ stageGroup G R k) (s : Generators K)
    (hs : s.elems.length ≤ width n * width n) :
    Fits (width n) (endpointRequest h (liftGenerators hK s)) := by
  have hf := flags_le_width (G := G) (R := R) (k := k) hV
  constructor
  · change Nat.card ((explored G R k) ⊕ Flag G R k) ≤ _
    rw [Nat.card_sum, Nat.card_coe_set_eq]
    exact (Nat.add_le_add ((Set.ncard_le_card _).trans hV)
      (flag_card_le.trans (Nat.mul_le_mul hV hV))).trans (Nat.le_add_right _ 2)
  · change Nat.card (Flag G R k × Flag G R k) ≤ _
    rw [Nat.card_prod]
    exact Nat.mul_le_mul hf hf
  · exact (liftGenerators_length _ _).trans (Nat.add_le_add hs (Nat.mul_le_mul hf hf))
  · exact fun _ => (bit_le _).trans (one_le_width n)

theorem color_fits (hV : Nat.card V ≤ n+n) (h : GammaHat d (liftGroup K))
    (s : Generators (equalGroup K)) (hs : s.elems.length ≤ width n * width n) :
    Fits (width n) (colorRequest h s) := by
  constructor
  · exact pair_degree_le hV
  · change Nat.card (frontier G R k) ≤ _
    rw [Nat.card_coe_set_eq]
    exact (Set.ncard_le_card _).trans ((vertices_le hV).trans (width_le_square n))
  · change (s.elems.map (pairHom K).rangeRestrict).length ≤ _
    rw [List.length_map]
    exact hs.trans (Nat.le_add_right _ _)
  · intro y
    exact (Set.ncard_le_card (G.neighborSet y.val)).trans (vertices_le hV)

theorem edge_fits (hV : Nat.card V ≤ n+n) (h : GammaHat d (liftGroup K))
    (s : Generators (colorGroup K)) (hs : s.elems.length ≤ width n * width n) :
    Fits (width n) (edgeRequest h s) := by
  constructor
  · exact pair_degree_le hV
  · change Nat.card ((frontier G R k) × (frontier G R k)) ≤ _
    rw [Nat.card_prod, Nat.card_coe_set_eq]
    exact Nat.mul_le_mul ((Set.ncard_le_card _).trans (vertices_le hV))
      ((Set.ncard_le_card _).trans (vertices_le hV))
  · exact hs.trans (Nat.le_add_right _ _)
  · exact fun _ => (bit_le _).trans (one_le_width n)

variable {solver : StringSolver d}

theorem layer_bounds (hc : Compressed solver) (hV : Nat.card V ≤ n+n)
    (h : GammaHat d (liftGroup (stageGroup G R k)))
    (s : Generators (stageGroup G R k)) (hs : s.elems.length ≤ width n * width n) :
    ((layerPlan h s).run solver).elems.length ≤ width n * width n ∧
    ∀ q ∈ (layerPlan h s).requests solver, Fits (width n) q := by
  let q₁ := endpointRequest h (liftGenerators le_rfl s)
  have h₁ : Fits (width n) q₁ := endpoint_fits hV h le_rfl s hs
  let q₂ := colorRequest h (solver q₁)
  have h₂ : Fits (width n) q₂ := color_fits hV h _ (hc.reply h₁)
  let q₃ := edgeRequest h (solver q₂)
  have h₃ : Fits (width n) q₃ := edge_fits hV h _ (hc.reply h₂)
  constructor
  · change ((solver q₃).elems.map _).length ≤ _
    rw [List.length_map]
    exact hc.reply h₃
  · intro q hq
    change q ∈ [q₁, q₂, q₃] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact h₁
    · exact h₂
    · exact h₃

theorem stage_bounds (hc : Compressed solver) (hV : Nat.card V ≤ n+n) (hr : R.ncard ≤ 2)
    (hG : DegreeBound G d) (hR : R.ncard ≤ d) (k : ℕ) :
    ((stagePlan hG hR k).run solver).elems.length ≤ width n * width n ∧
    ∀ q ∈ (stagePlan hG hR k).requests solver, Fits (width n) q := by
  induction k with
  | zero =>
    refine ⟨?_, fun _ h => False.elim (List.not_mem_nil h)⟩
    change (elements (stageGroup G R 0)).length ≤ _
    rw [length_elements]
    exact (initial_size hr).trans ((two_le_width n).trans (width_le_square n))
  | succ k ih =>
    rw [stagePlan, Query.run_bind, Query.requests_bind]
    have step := layer_bounds hc hV (lift_gammaHat hG (stage_gammaHat hG hR k)) _ ih.1
    exact ⟨step.1, fun q hq => (List.mem_append.mp hq).elim (ih.2 q) (step.2 q)⟩

theorem graphPlan_fits {solver : StringSolver (max 5 d)} (hc : Compressed solver)
    (G H : SimpleGraph (Fin n)) (hG : DegreeBound G d) (hH : DegreeBound H d) :
    ∀ q ∈ (graphPlan G H hG hH).requests solver, Fits (width n) q := by
  unfold graphPlan
  split
  · exact fun _ h => False.elim (List.not_mem_nil h)
  · rw [Query.requests_bind, Query.requests, List.append_nil,
      isoPlan, Query.requests_bind, Query.requests, List.append_nil]
    apply tablePlan_requests (n := n) _ _ _ _ (by simp) (by simp)
    intro X _ F R hX hr hF hR k
    exact (stage_bounds hc hX hr hF hR k).2

end GI.Graph
