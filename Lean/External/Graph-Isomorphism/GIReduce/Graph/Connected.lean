module

public import GIReduce.Graph.Batch
public import GIReduce.Graph.RootSearch

@[expose] public section

/-!
# Simultaneous rooted comparisons

Only one root of the first component is fixed. All roots on the other
side are tried and a successful restricted isomorphism is retained.
-/

noncomputable section

namespace GI.Graph

open SimpleGraph

variable {d : ℕ} {V W : Type} [Finite V] [Finite W]
  {G : SimpleGraph V} {H : SimpleGraph W} (hd : 2 ≤ d)
  (hG : DegreeBound G d) (hH : DegreeBound H d)
  (cG : G.Connected) (cH : H.Connected)

def firstVertex (cG : G.Connected) : V :=
  let _ := cG.nonempty
  (Finite.equivFin V).symm ⟨0, Nat.card_pos⟩

/-- Use the maximum of the two component orders as the layer limit. -/
def rootedPlan (hd : 2 ≤ d) (hG : DegreeBound G d) (hH : DegreeBound H d)
    (cG : G.Connected) (cH : H.Connected) (r : V) (t : W) : Plan d (Option (G ≃g H)) :=
  (stagePlan (degreeBound_sum hG hH) ((roots_ncard r t).le.trans hd)
    (max (Nat.card V) (Nat.card W))).bind fun s =>
  .done ((rootWitness cG.preconnected cH.preconnected
    (explored_roots_eq_univ G H r t cG.preconnected cH.preconnected
      (le_max_left _ _) (le_max_right _ _)) s).map Subtype.val)

variable (solver : StringSolver d)

theorem rootedPlan_none (r : V) (t : W) :
    (rootedPlan hd hG hH cG cH r t).run solver = none ↔ ¬ ∃ f : G ≃g H, f r = t := by
  rw [rootedPlan, Query.run_bind, Query.run, Option.map_eq_none_iff, rootWitness_none_iff]

theorem rootedPlan_count (r : V) (t : W) :
    ((rootedPlan hd hG hH cG cH r t).requests solver).length =
      3 * max (Nat.card V) (Nat.card W) := by
  rw [rootedPlan, Query.requests_bind, Query.requests, List.append_nil, stagePlan_count]

/-- Components of different orders are rejected without a stabilization. -/
def connectedPlan (hd : 2 ≤ d) (hG : DegreeBound G d) (hH : DegreeBound H d)
    (cG : G.Connected) (cH : H.Connected) : Plan d (Option (G ≃g H)) :=
  if Nat.card V = Nat.card W then
    (batch (rootedPlan hd hG hH cG cH (firstVertex cG))).bind fun t =>
      .done ((elements W).findSome? t)
  else .done none

theorem connectedPlan_none :
    (connectedPlan hd hG hH cG cH).run solver = none ↔ ¬ Nonempty (G ≃g H) := by
  unfold connectedPlan
  split
  · rw [Query.run_bind, Query.run, findSome_none_iff]
    simp only [mem_elements, forall_true_left, batch_run, rootedPlan_none]
    constructor
    · rintro h ⟨f⟩
      exact h (f (firstVertex cG)) ⟨f, rfl⟩
    · exact fun h _ ⟨f, _⟩ => h ⟨f⟩
  · rename_i ne
    exact iff_of_true rfl (fun ⟨f⟩ => ne (Nat.card_congr f.toEquiv))

theorem connectedPlan_count {n : ℕ} (hV : Nat.card V ≤ n) (hW : Nat.card W ≤ n) :
    ((connectedPlan hd hG hH cG cH).requests solver).length ≤ n * (3 * n) := by
  unfold connectedPlan
  split
  · rw [Query.requests_bind, Query.requests, List.append_nil]
    refine le_trans (batch_count _ solver (b := 3 * n) ?_) (Nat.mul_le_mul_right _ hW)
    intro t
    rw [rootedPlan_count]
    exact Nat.mul_le_mul_left _ (max_le hV hW)
  · exact Nat.zero_le _

theorem connectedPlan_requests {q : Request d}
    (hq : q ∈ (connectedPlan hd hG hH cG cH).requests solver) :
    ∃ t : W, q ∈ (stagePlan (degreeBound_sum hG hH)
      ((roots_ncard (firstVertex cG) t).le.trans hd) (max (Nat.card V) (Nat.card W))).requests solver := by
  unfold connectedPlan at hq
  split at hq
  · rw [Query.requests_bind, Query.requests, List.append_nil, mem_batch_requests] at hq
    obtain ⟨t, ht⟩ := hq
    rw [rootedPlan, Query.requests_bind, Query.requests, List.append_nil] at ht
    exact ⟨t, ht⟩
  · contradiction

end GI.Graph
