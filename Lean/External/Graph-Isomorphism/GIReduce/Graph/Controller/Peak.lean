module

public import GIReduce.Graph.Controller.Sum
public import GIReduce.Graph.Controller.RootWidths

@[expose] public section

/-!
# A score for a single vertex

A root's peak is the maximum size of the first service domain in
its own component. Include the saturated layer. The score is computable
without a comparison partner and is invariant under rooted isomorphisms.
-/

noncomputable section

namespace GI.Graph

open SimpleGraph

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

def peak (G : SimpleGraph V) (a : V) : ℕ :=
  (Finset.range (Nat.card V + 1)).sup (flagDegree G {a})

theorem peak_le (a : V) {w : ℕ} :
    peak G a ≤ w ↔ ∀ j ≤ Nat.card V, flagDegree G {a} j ≤ w := by
  simp only [peak, Finset.sup_le_iff, Finset.mem_range, Nat.lt_succ_iff]

theorem degree_le_peak_of_le (G : SimpleGraph V) (a : V) {k : ℕ} (h : k ≤ Nat.card V) :
    flagDegree G {a} k ≤ peak G a :=
  (peak_le _).mp le_rfl k h

variable [Finite V] [Finite W]

theorem order_le_peak (c : G.Connected) (a : V) : Nat.card V ≤ peak G a := by
  simpa only [saturated_degree c a le_rfl] using degree_le_peak_of_le G a le_rfl

theorem degree_le_peak_connected (c : G.Connected) (a : V) (k : ℕ) :
    flagDegree G {a} k ≤ peak G a := by
  rcases le_total (Nat.card V) k with h | h
  · rw [saturated_degree c a h]
    exact order_le_peak c a
  · exact degree_le_peak_of_le G a h

theorem component_peak (c : G.ConnectedComponent) (a : c) :
    peak G a.val = peak c.toSimpleGraph a := by
  apply le_antisymm
  · apply (peak_le _).mpr
    intro k _
    rw [component_degree c a]
    exact degree_le_peak_connected c.connected_toSimpleGraph a k
  · apply (peak_le _).mpr
    intro k hk
    rw [← component_degree c a]
    exact degree_le_peak_of_le G a (hk.trans (component_size c))

theorem degree_le_peak (G : SimpleGraph V) (a : V) (k : ℕ) :
    flagDegree G {a} k ≤ peak G a := by
  let c := G.connectedComponentMk a
  let x : c := ⟨a,rfl⟩
  change flagDegree G {x.val} k ≤ peak G x.val
  rw [component_degree c x,component_peak c x]
  exact degree_le_peak_connected c.connected_toSimpleGraph x k

theorem peak_iso (f : G ≃g H) (a : V) : peak H (f a) = peak G a := by
  unfold peak
  rw [Nat.card_congr f.toEquiv]
  exact Finset.sup_congr rfl fun k _ => (ClosedRange.iso f).degree a k

theorem stage_le_peaks (cG : G.Connected) (cH : H.Connected) (a : V) (b : W) :
    stageWidth G H a b ≤ peak G a + peak H b := by
  apply (stageWidth_le a b).mpr
  constructor
  · rw [Nat.card_sum]
    exact Nat.add_le_add (order_le_peak cG _) (order_le_peak cH _)
  · intro k _
    rw [sum_degree]
    exact Nat.add_le_add (degree_le_peak _ _ _) (degree_le_peak _ _ _)

theorem self_width (c : G.Connected) (a : V) :
    stageWidth G G a a = peak G a + peak G a := by
  apply le_antisymm (stage_le_peaks c c a a)
  let w := stageWidth G G a a
  have data := (stageWidth_le (G := G) (H := G) a a (w := w)).mp le_rfl
  have bound : peak G a ≤ w / 2 := by
    apply (peak_le a).mpr
    intro k hk
    rcases Nat.lt_or_eq_of_le hk with klt | rfl
    · have h := data.2 k (by omega)
      rw [sum_degree] at h
      omega
    · have h := data.1
      rw [Nat.card_sum] at h
      rw [saturated_degree c a le_rfl]
      omega
  change _ ≤ w
  omega

theorem rootScore_self_lower (c : G.Connected) (a : V) :
    peak G a + peak G a ≤ rootScore G G a := by
  rw [← self_width c a]
  exact (rootScore_le _).mp le_rfl _

end GI.Graph
