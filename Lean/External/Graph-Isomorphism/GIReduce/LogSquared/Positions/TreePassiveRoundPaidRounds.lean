module

public import GIReduce.LogSquared.Positions.TreePassiveRoundPaidFrame

@[expose] public section

/-!
# Record each visited dimension from the first frame through the last enumeration
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree GI.LogSquared.Models
variable {p ℓ t W j a b k q : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}

variable (K : PanelKit p) (ht : 0 < t)

def lastHistory : History p ℓ t W 8 := by
  intro Y _ _ z v _ _ _ _ _ _
  exact [v.d]

def history : ∀ (k j : ℕ), j+k = 8 → History p ℓ t W j
  | 0, j, hj => by
      have he : j = 8 := by omega
      subst j
      exact lastHistory
  | k+1, j, hj => frameHistory K ht
      (rounds K.main ht (K.engine ℓ) k (j+1) (by omega))
      (history k (j+1) (by omega))

theorem history_paid (k j : ℕ) (hj : j+k = 8) :
    History.Paid K.main k (history (ℓ := ℓ) (W := W) K ht k j hj) := by
  induction k generalizing j with
  | zero =>
    have h : j = 8 := by omega
    subst j
    intro Y _ _ z v _ _ _ _ _ _ _ _ _ _ hp _ _ _ _ _
    exact Recorded.terminal hp (v.squared 0)
  | succ k ih =>
    exact frame_history_paid K ht
      (rounds K.main ht (K.engine ℓ) k (j+1) (by omega))
      (history (W := W) (ℓ := ℓ) K ht k (j+1) (by omega))
      (ih (j+1) (by omega))

def observed (v : Instance p Y z)
    (hs : Group.IsSolvable (perm v.q.incl).toPerm.range) (U : Bases v)
    (s : 0 < v.d → PanelState p ℓ v.P) (r : InRound t (pairRate 1) W j v.P)
    (h8 : j = 8 → v.active ≤ (pairRate 1 * Named.orderRate)^8 * W)
    (hj : j+k = 8) (a : ℕ) : v.Certificate × List ℕ :=
  ⟨rounds K.main ht (K.engine ℓ) k j hj v hs U s r h8,
    history K ht k j hj v hs U s r h8 a⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end
