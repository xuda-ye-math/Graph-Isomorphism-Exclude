module

public import GIReduce.Graph.Controller.Peak

@[expose] public section

/-!
# Rooted trials restricted to a common peak

The candidate first root may be chosen before examining the target.
Its image under any isomorphism has precisely the same peak. It is
therefore safe to skip other second roots without a string request.
-/

noncomputable section

namespace GI.Graph

open SimpleGraph

variable {V W : Type} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
  {d : ℕ} (hd : 2 ≤ d) (hG : DegreeBound G d) (hH : DegreeBound H d)
  (cG : G.Connected) (cH : H.Connected) (a : V) (b : W)

def trial (hd : 2 ≤ d) (hG : DegreeBound G d) (hH : DegreeBound H d)
    (cG : G.Connected) (cH : H.Connected) (a : V) (b : W) : Plan d (Option (G ≃g H)) :=
  if peak G a = peak H b then rootedPlan hd hG hH cG cH a b else .done none

def compareAt (hd : 2 ≤ d) (hG : DegreeBound G d) (hH : DegreeBound H d)
    (cG : G.Connected) (cH : H.Connected) (a : V) : Plan d (Option (G ≃g H)) :=
  if Nat.card V = Nat.card W then
    (batch (trial hd hG hH cG cH a)).bind fun t => .done ((elements W).findSome? t)
  else .done none

variable (f : StringSolver d)

theorem trial_none :
    (trial hd hG hH cG cH a b).run f = none ↔ ¬ ∃ u : G ≃g H, u a = b := by
  unfold trial
  split
  · exact rootedPlan_none ..
  · rename_i ne
    refine iff_of_true rfl ?_
    rintro ⟨u,rfl⟩
    exact ne (peak_iso u a).symm

theorem compareAt_none :
    (compareAt hd hG hH cG cH a).run f = none ↔ ¬ Nonempty (G ≃g H) := by
  unfold compareAt
  split
  · rw [Query.run_bind, Query.run, findSome_none_iff]
    simp only [mem_elements,forall_true_left,batch_run,trial_none]
    constructor
    · rintro h ⟨u⟩
      exact h (u a) ⟨u,rfl⟩
    · rintro h _ ⟨u,_⟩
      exact h ⟨u⟩
  · rename_i ne
    exact iff_of_true rfl fun ⟨u⟩ => ne (Nat.card_congr u.toEquiv)

theorem compareAt_calls :
    ((compareAt hd hG hH cG cH a).requests f).length ≤
      if Nat.card V = Nat.card W then 3 * Nat.card V * Nat.card W else 0 := by
  unfold compareAt
  split
  · rename_i eq
    rw [Query.requests_bind, Query.requests, List.append_nil, Nat.mul_comm (3 * Nat.card V)]
    apply batch_count
    intro t
    unfold trial
    split
    · rw [rootedPlan_count,eq,max_self]
    · exact Nat.zero_le _
  · exact le_rfl

theorem trial_fits (hf : Compressed f) :
    ∀ q ∈ (trial hd hG hH cG cH a b).requests f, Fits (peak G a + peak G a) q := by
  unfold trial
  split
  · rename_i score
    exact rooted_width_upper hf hd hG hH cG cH a b
      ((stage_le_peaks cG cH a b).trans (by rw [score]))
  · exact fun _ h => False.elim (List.not_mem_nil h)

theorem compareAt_fits (hf : Compressed f) :
    ∀ q ∈ (compareAt hd hG hH cG cH a).requests f, Fits (peak G a + peak G a) q := by
  unfold compareAt
  split
  · rw [Query.requests_bind, Query.requests, List.append_nil]
    intro q hq
    obtain ⟨t,ht⟩ := (mem_batch_requests ..).mp hq
    exact trial_fits hd hG hH cG cH a t f hf q ht
  · exact fun _ h => False.elim (List.not_mem_nil h)

end GI.Graph
