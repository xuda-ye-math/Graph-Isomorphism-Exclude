module

public import GIReduce.LogSquared.Positions.TreeDualImageFinalPrice
public import GIReduce.LogSquared.Positions.TreeDualImageAgain
public import GIReduce.LogSquared.Positions.BlockMotionSupply

@[expose] public section

/-!
# Joint accounting for the last change with a mathematical panel solver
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
open GI.LogSquared.Models FrameTree.Levels
variable {p r w W u d s : ℕ} [Fact p.Prime] {Z α : Type}
    (l : Level p r w u Z α (levelLimit r w * d))
    [Fintype (Supported l.B)] [Fintype Z] [DecidableEq Z]
    (hr : 0 < r) (hs : s ≤ 2^r) (hw : w ≤ W) (hW : W ≤ s*r)
    (hu : u ≤ envelope (r*W) (Nat.clog 2 r))

def mathematicalKit (p : ℕ) [Fact p.Prime] (main : CFSG) (c : CoverFacts) (f : PolarFacts) :
    PanelKit p :=
  ⟨main,c,f,coordinateWork finiteMeets (Blocks.Motion.supply p)⟩

variable (K : PanelKit p)

include hs hw hW hu in
theorem Level.last_price :
    let bound := d^2 * 2^(stopRate * (W+r^2))
    l.totalVisits hr K ≤ bound ∧
    (l.leaves hr K).length ≤ bound ∧
    ((l.leaves hr K).map leafBound).sum ≤ bound * leafBound (levelLimit r w * d) := by
  have hb := final_bound d hr hs hw hW (hu.trans (envelope_last r W))
  refine ⟨(l.totalVisits_le hr K).trans (le_trans ?_ hb),
    (l.leaves_count hr K).trans hb,(l.leaves_work hr K).trans (Nat.mul_le_mul_right _ hb)⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.le_add_left (entryRate smallRate) (terminalRate smallRate))) _))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

