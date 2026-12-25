module

public import GIReduce.LogSquared.Positions.TreePassiveRoundNullHistory

@[expose] public section

/-!
# The complete screened answer and its dimension census, including zero input
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree GI.LogSquared.Models
variable {p ℓ t W j a b k q : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}

variable (K : PanelKit p) (v : Instance p Y z)
    (h : v.P.inPrime p) (s : ∀ i, Small (z.t^14) (v.P.T i))
    (ha : v.Tuned) (ht : z.t = eighth z.r)
    (hs : Group.IsSolvable (perm v.q.incl).toPerm.range)
local notation "state₀" => firstState v h s ha ht
open FrameTree.Levels
omit [Fintype Y] [DecidableEq Y] in
include ht in
theorem initial_round : InRound z.t (pairRate 1) v.P.widthSum 0 v.P :=
  v.P.initial (by rw [ht]; exact eighth_spec _) (le_refl _)

local notation "begin₀" => initial_round v ht

def monitored : v.Certificate × List ℕ :=
  observed K (state₀).window.threshold v hs (panelBases v) (fun _ => state₀)
    begin₀ (by omega) (k := 8) rfl 1

theorem monitored_answer :
    (monitored K v h s ha ht hs).1 =
      panelSolve K.main K.covers K.polar v state₀ K.work hs (panelBases v) ht := rfl

def entryRate (C : ℕ) := historyRate 8 1 (C*512) 2

theorem monitored_cost {C : ℕ} (ini : InitialBounds v.P C) :
    let l := (monitored K v h s ha ht hs).2
    let cost := v.d^2 * 2^(entryRate C * (v.P.widthSum + z.r^2))
    squares l ≤ cost ∧ l.length ≤ cost := by
  by_cases hp : 0 < v.d
  · exact observed_price K (state₀).window.threshold v hs (panelBases v)
      (fun _ => state₀) begin₀ (by omega) (k := 8) rfl hp (a := 1) (fun _ => rfl)
      le_rfl (initial_charge v ini ha ht) (initial_weight v ini)
  · have hz : (monitored K v h s ha ht hs).2 = [] :=
      history_empty K (state₀).window.threshold v (Nat.eq_zero_of_not_pos hp) hs (panelBases v)
        (fun _ => state₀) begin₀ (by omega) (k := 7) rfl 1
    intro l cost
    dsimp only [l]
    rw [hz]
    exact ⟨Nat.zero_le _,Nat.zero_le _⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

