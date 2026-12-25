module

public import GIReduce.LogSquared.Positions.TreeDualPanelInstall

@[expose] public section

/-!
# Restrict the actual passive image and delete exactly the complementary batch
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

structure FrameData (v : Instance p Y z) (Z : Type) (B : O → PassiveFactor p r)
    (W u : ℕ) where
  atlas : Atlas v.P p r
  passive : PassiveData (perm v.q.incl).toPerm.range Z B
  sum : (∑ i, passiveWidth (B i)) + atlas.sum ≤ W
  score : v.P.score ≤ u

variable (a : FrameData v Z B W u)

def FrameData.width := (∑ i, passiveWidth (B i)) + a.atlas.sum

theorem FrameData.kernel :
    r.sqrt * (∑ i, Nat.clog 2 (Nat.card (a.atlas.slots i).matrix.ker)) ≤ 1024 * a.width :=
  a.atlas.charge.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

include a in
theorem FrameData.weight :
    v.weight (66 * ∑ i, passiveWidth (B i)) = v.d^2 * 2^(66 * a.width) := by
  change v.d^2 * 2^(66 * (∑ i, passiveWidth (B i)) + ∑ i, 2 * v.P.w i) = _
  simp only [a.atlas.weights,FrameData.width,Atlas.sum,Nat.mul_add,Finset.mul_sum,
    ← Nat.mul_assoc]

variable [Fintype Y] [DecidableEq Y] (D : Setup v) (j : (D.front v).Job)

def FrameData.next : FrameData (D.next v j) Z B W u where
  atlas := a.atlas.drop j.1
  passive := restrictPassive a.passive _ (inclusion_injective (D.subgroup v j))
  sum := (Nat.add_le_add_left (a.atlas.drop_sum j.1) _).trans a.sum
  score := (D.score_le v j).trans a.score

theorem FrameData.width_next : (a.next D j).width ≤ a.width :=
  Nat.add_le_add_left (a.atlas.drop_sum j.1) _

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

