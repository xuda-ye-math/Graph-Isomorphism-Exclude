module

public import GIReduce.LogSquared.Positions.TreeDualTraceFrame

@[expose] public section

/-!
# One common allowance for passive visits and solvable leaf work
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
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport FrameTree FrameTree.Levels
variable {r W s w d u n : ℕ}

def fund (r W n : ℕ) := 2^(stopRate * (W+r^2)) * (1 + leafBound n)

theorem fund_pos : 0 < fund r W n :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.add_pos_left (by decide) _)

theorem limit_le (hr : 0 < r) (hw : w ≤ W) :
    levelLimit r w ≤ 2^(shiftBits r W) :=
  Nat.pow_le_pow_right (by decide) ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
    (transfer_bits hr hw))

theorem fund_add {a b m : ℕ} (ha : a ≤ d^2 * 2^(stopRate * (W+r^2)))
    (hb : b ≤ d^2 * 2^(stopRate * (W+r^2)) * leafBound m) (hm : m ≤ n) :
    a+b ≤ fund r W n * d^2 := by
  have le : leafBound m ≤ leafBound n := by unfold leafBound; gcongr
  refine (Nat.add_le_add ha (hb.trans (Nat.mul_le_mul_left _ le))).trans_eq ?_
  rw [fund,Nat.mul_comm _ (d^2),← mul_assoc,mul_add _ 1,mul_one]

variable {p : ℕ} [Fact p.Prime] {Z α : Type}
    (l : Level p r w u Z α (levelLimit r w * d))
    [Fintype (Supported l.B)] [Fintype Z] [DecidableEq Z]
    (K : PanelKit p) (hr : 0 < r)

def Level.finishCost :=
  l.totalVisits hr K + ((l.leaves hr K).map leafBound).sum

theorem Level.finishCost_bound (hs : s ≤ 2^r) (hw : w ≤ W) (hW : W ≤ s*r)
    (hu : u ≤ envelope (r*W) (Nat.clog 2 r)) (hn : 2^(shiftBits r W) * d ≤ n) :
    l.finishCost K hr ≤ fund r W n * d^2 := by
  have h := l.last_price hr hs hw hW hu K
  exact fund_add h.1 h.2.2 ((Nat.mul_le_mul_right _ (limit_le hr hw)).trans hn)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

