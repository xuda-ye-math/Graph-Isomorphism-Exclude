module

public import GIReduce.LogSquared.Positions.TreeDualTraceAdvance

@[expose] public section

/-!
# The child charges fit the parent gap even for adaptive repeated queries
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
open Function Module GI.LogSquared.Models
variable {p r s W t : ℕ} [Fact p.Prime] {Z : Type} [Fintype Z] [DecidableEq Z]
    (K : PanelKit p) (hr : highThreshold ≤ r) (ht : 64 * Named.orderRate ≤ t)
    (hs : s ≤ 2^r) (hW : W ≤ s*r)

variable {w u d : ℕ} {α : Type} (hw : w ≤ W)
    (l : Level p r w u Z α (levelLimit r w * d))

variable {k n : ℕ} (go : Down p r W (u/2) Z) (cost : DownCost p r W (u/2) Z)

def roundCost :=
  ((l.round.program.requests (advance K hr ht hs hW hw l go)).map
    (advanceCost K hr ht hs hW hw l go cost)).sum

theorem roundCost_bound (hcap : u ≤ r*W) (hc : GoodCost t k n cost)
    (hn : room r W (k+1) * d ≤ n) :
    roundCost K hr ht hs hW hw l go cost ≤ (fund r W n + (k+1)) *
      ((frameFactor r W t (k+1) u * 2^(shiftBits r W)) * (d^2 * 2^(66*w))) := by
  let reply := advance K hr ht hs hW hw l go
  let bill := advanceCost K hr ht hs hW hw l go cost
  have h := l.transfer_local bill (32*r) t 66 reply (large_positive hr) hw
  rw [List.map_map] at h
  unfold roundCost
  refine (List.sum_le_sum (fun i hi => advanceCost_bound K hr ht hs hW hw l go cost
    hcap hc i (l.room_child hr hw hn reply i hi))).trans ?_
  rw [List.sum_map_mul_left,List.sum_map_mul_left,
    Nat.mul_assoc (frameFactor r W t (k+1) u) (2^(shiftBits r W))]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

