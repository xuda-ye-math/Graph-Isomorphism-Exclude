module

public import GIReduce.Graph.Controller.RootWidths
public import Isomorphism.Controller.Dispatch

@[expose] public section

/-!
# Certifying a controller log without a chosen enumeration

For each equal-order pair the reference trace visits all second roots.
The caller can choose a first root of least score. The reference trace
may use any first root. This permits deterministic selection by a scan
of the finite lists available to the caller.
-/

namespace GI.Graph

open SimpleGraph

variable {V W : Type} [Finite V] [Finite W] {d n w : ℕ}

theorem Fits.mono {q : Request d} {u : ℕ} (h : Fits u q) (le : u ≤ w) :
    Fits w q :=
  let sq := Nat.mul_le_mul le le
  ⟨h.degree.trans le, h.positions.trans sq, h.listLength.trans (Nat.add_le_add sq sq),
    fun i => (h.color i).trans le⟩

theorem connected_score_lower {G : SimpleGraph V} {H : SimpleGraph W}
    {f : StringSolver d} (hd : 2 ≤ d) (hG : DegreeBound G d) (hH : DegreeBound H d)
    (cG : G.Connected) (cH : H.Connected) (eq : Nat.card V = Nat.card W)
    (hs : ∀ q ∈ (connectedPlan hd hG hH cG cH).requests f, Fits w q) :
    rootScore G H (firstVertex cG) ≤ w := by
  rw [connectedPlan, ite_eq_left eq, Query.requests_bind, Query.requests, List.append_nil] at hs
  refine (rootScore_le _).mpr fun t => rooted_width_lower (f := f) hd hG hH cG cH _ t ?_
  exact fun q hq => hs q ((mem_batch_requests ..).mpr ⟨t,hq⟩)

variable {G H : SimpleGraph (Fin n)}

theorem graphPlan_score_lower (hn : 0 < n) {f : StringSolver (max 5 d)}
    (hG : DegreeBound G d) (hH : DegreeBound H d)
    (hs : ∀ q ∈ (graphPlan G H hG hH).requests f, Fits w q)
    (i j : Index G H) (eq : Nat.card (carrier i) = Nat.card (carrier j)) :
    rootScore (piece i) (piece j) (firstVertex (piece_connected i)) ≤ w := by
  rw [graphPlan, ite_eq_right (Nat.ne_of_gt hn), Query.requests_bind, Query.requests, List.append_nil,
    isoPlan, Query.requests_bind, Query.requests, List.append_nil, tablePlan] at hs
  have low : 2 ≤ max 5 d := by omega
  apply connected_score_lower (f := f) low
    (degreeBound_piece (hG.mono (le_max_right _ _)) (hH.mono (le_max_right _ _)) i)
    (degreeBound_piece (hG.mono (le_max_right _ _)) (hH.mono (le_max_right _ _)) j)
    (piece_connected i) (piece_connected j) eq
  intro q hq
  exact hs q ((mem_batch_requests ..).mpr ⟨i, (mem_batch_requests ..).mpr ⟨j, hq⟩⟩)

/-- This check uses the actual list and graph sizes, without a reference solver. -/
def WithinComparison (G H : SimpleGraph (Fin n)) (q : Request d) : Prop :=
  ∃ i j : Index G H, Nat.card (carrier i) = Nat.card (carrier j) ∧
    ∀ r, Fits (rootScore (piece i) (piece j) r) q

theorem within_minimizer (i j : Index G H)
    (eq : Nat.card (carrier i) = Nat.card (carrier j))
    {r : carrier i} (minimizes : ∀ a,
      rootScore (piece i) (piece j) r ≤ rootScore (piece i) (piece j) a)
    {q : Request d} (fit : Fits (rootScore (piece i) (piece j) r) q) :
    WithinComparison G H q :=
  ⟨i,j,eq,fun a => fit.mono (minimizes a)⟩

theorem dominated_of_geometry (hn : 0 < n) (f : StringSolver (max 5 d))
    (hG : DegreeBound G d) (hH : DegreeBound H d)
    (qs : List (Request (max 5 d))) (count : qs.length ≤ pairCount G H)
    (shape : ∀ q ∈ qs, WithinComparison G H q) :
    Dominated qs ((graphPlan G H hG hH).requests f) where
  count := by rw [(graphPlan_counts f G H hG hH).1, ite_eq_right (Nat.ne_of_gt hn)]; exact count
  fits := by
    intro w hw q hq
    obtain ⟨i,j,eq,h⟩ := shape q hq
    exact (h _).mono (graphPlan_score_lower hn hG hH hw i j eq)

end GI.Graph
