module

public import GIReduce.LogSquared.Positions.TreeDualRootComparison

@[expose] public section

/-!
# The initial division and every product change meet the terminal envelope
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
open FrameTree.Levels
variable {r W u k : ℕ}

/-- Remaining frames and square allowance at entry to iterateLevels. -/
structure Schedule (r W k u : ℕ) : Prop where
  depth : k ≤ Nat.clog 2 r
  current : u ≤ r*W
  final : u / 2^k ≤ envelope (r*W) (Nat.clog 2 r)

theorem schedule_root (r W : ℕ) :
    Schedule r W (Nat.clog 2 r - 1) (r*W / 2) := by
  refine ⟨Nat.sub_le _ _,Nat.div_le_self _ _,?_⟩
  rw [Nat.div_div_eq_div_mul,← pow_succ',FrameTree.Levels.envelope]
  exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide)
    (show Nat.clog 2 r ≤ Nat.clog 2 r - 1 + 1 by omega)) (Nat.pow_pos (by decide))

theorem Schedule.next (s : Schedule r W (k+1) u) : Schedule r W k (u/2) := by
  refine ⟨(Nat.le_succ k).trans s.depth,(Nat.div_le_self _ _).trans s.current,?_⟩
  rw [Nat.div_div_eq_div_mul,← pow_succ']
  exact s.final

theorem Schedule.cutoff (s : Schedule r W 0 u) :
    u ≤ envelope (r*W) (Nat.clog 2 r) := by
  simpa using s.final

theorem Schedule.enumeration (s : Schedule r W 0 u) : u ≤ W :=
  s.cutoff.trans (envelope_last r W)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

