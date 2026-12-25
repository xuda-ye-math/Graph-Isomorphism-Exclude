module

public import GIReduce.LogSquared.Positions.TreeDualTraceFund

@[expose] public section

/-!
# Charge direct terminal comparisons with the same allowance as final enumeration
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open FrameTree FrameTree.Levels
variable {p r u W : ℕ} [Fact p.Prime] {O Z Y : Type} [Fintype O] {z : Limits}
    {B : O → PassiveFactor p r} {v : Instance p Y z}


open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {n s : ℕ} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    [Fintype (Supported B)] (a : FrameData v Z B W u) (K : PanelKit p) (hr : 0 < r)
    (g : v.q.H)

def FrameData.terminalCost :=
  squares (a.last K hr g).2 +
    (((terminalFamily B hr a.passive_bound).terminalList (a.lastJob hr g) K
      (a.last_solvable hr g)).map leafBound).sum

include hr in
theorem terminal_exponent (hs : s ≤ 2^r) (hw : W ≤ s*r) :
    endRate * (W + (terminalRadius r W)^2) ≤ stopRate * (W+r^2) := by
  have hl : W + (terminalRadius r W)^2 ≤ 9*(W+r^2) := by
    have := terminal_square hr hs hw
    omega
  refine (Nat.mul_le_mul_left _ hl).trans ?_
  rw [← Nat.mul_assoc,Nat.mul_comm endRate 9]
  exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem FrameData.terminalCost_bound (hs : s ≤ 2^r) (hw : W ≤ s*r) (hd : v.d ≤ n) :
    a.terminalCost K hr g ≤ fund r W n * v.d^2 := by
  have he := terminal_exponent hr hs hw
  have ha := (terminal_width B hr a.passive_bound).le.trans a.passive_bound
  refine fund_add ?_ ?_ hd
  · refine (a.last_visits K hr g).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ?_))
    exact (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans he
  · refine ((terminalFamily B hr a.passive_bound).terminal_work (a.lastJob hr g) K
      (a.last_solvable hr g)).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide) ?_)))
    exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right ha _)).trans he

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

