module

public import GIReduce.Graph.Controller.Trials
public import Isomorphism.Controller.Geometry

@[expose] public section

/-!
# Comparing components after the minimum-peak choice

For a component i the reference table includes the self-comparison
of its first root against itself. This pays two copies of that root's
peak. The caller can spend at most this width on an equal-peak trial
against any component j.
-/

namespace GI.Graph

variable {n d : ℕ} {G H : SimpleGraph (Fin n)}

theorem within_peak (i : Index G H) {x : carrier i}
    (least : ∀ a, peak (piece i) x ≤ peak (piece i) a)
    {q : Request d} (fit : Fits (peak (piece i) x + peak (piece i) x) q) :
    WithinComparison G H q :=
  ⟨i,i,rfl,fun a => fit.mono
    ((Nat.add_le_add (least a) (least a)).trans (rootScore_self_lower (piece_connected i) a))⟩

theorem within_pair (hd : 2 ≤ d) (hG : DegreeBound G d) (hH : DegreeBound H d)
    (i j : Index G H) {a : carrier i} (least : ∀ x, peak (piece i) a ≤ peak (piece i) x)
    {f : StringSolver d} (hf : Compressed f)
    {q : Request d} (hq : q ∈ (compareAt hd (degreeBound_piece hG hH i)
      (degreeBound_piece hG hH j) (piece_connected i) (piece_connected j) a).requests f)
    (e : Numbering q) : WithinComparison G H e.request := by
  apply within_peak i least
  exact e.request_fits.mpr (compareAt_fits _ _ _ _ _ _ f hf q hq)

end GI.Graph
