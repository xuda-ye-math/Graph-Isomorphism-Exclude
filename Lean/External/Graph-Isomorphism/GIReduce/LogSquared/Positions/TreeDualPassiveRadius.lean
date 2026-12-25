module

public import GIReduce.LogSquared.Positions.TreeDualPassiveInitial

@[expose] public section

/-!
# The passive solver may absorb the accumulated count with linear radius overhead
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

variable {r W s : ℕ}

theorem terminal_linear (hr : 0 < r) (hs : s ≤ 2^r) (hw : W ≤ s*r) :
    terminalRadius r W ≤ 3*r := by
  have ht : 2 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ r from hr)
  have h : W ≤ 2^r*2^r := hw.trans (Nat.mul_le_mul hs (Nat.lt_two_pow_self.le))
  apply max_le (Nat.le_mul_of_pos_left _ (by decide))
  apply Nat.clog_le_of_le_pow
  rw [Nat.mul_comm,pow_mul,pow_succ,pow_two]
  have hu : 2 ≤ 2^r*2^r := ht.trans (Nat.le_mul_of_pos_right _ (by positivity))
  exact (Nat.add_le_add h hu).trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ ht)

theorem terminal_square (hr : 0 < r) (hs : s ≤ 2^r) (hw : W ≤ s*r) :
    (terminalRadius r W)^2 ≤ 9*r^2 := by
  refine (Nat.pow_le_pow_left (terminal_linear hr hs hw) 2).trans_eq ?_
  rw [mul_pow]
  rfl

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

