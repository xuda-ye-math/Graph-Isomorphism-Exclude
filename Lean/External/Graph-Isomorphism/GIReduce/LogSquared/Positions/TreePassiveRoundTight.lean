module

public import GIReduce.LogSquared.Positions.TreePassiveRoundPrune

@[expose] public section

/-!
# Use the maximum dimension to pay only one copy of the change index
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable {p : ℕ} [Fact p.Prime] {Y : Type} {z z' : Limits}
    {t C W j : ℕ}

variable {R : Encoding p} {v : Instance p Y z} (s : Switch R v C)

variable (f : ∀ i, s.value i)

theorem Switch.square_sum :
    ((s.plan.requests f).map (fun i => s.dim i ^ 2)).sum ≤ 2^s.bound * v.d^2 := by
  have hm (i : s.Job) (hi : i ∈ s.plan.requests f) :
      s.dim i ^ 2 ≤ s.dim i * v.d := by
    rw [pow_two]
    exact Nat.mul_le_mul_left _ (s.small f i hi)
  refine (List.sum_le_sum hm).trans ?_
  rw [List.sum_map_mul_right,pow_two,← mul_assoc]
  exact Nat.mul_le_mul_right _ (s.total f)

theorem Switch.child_cost (A : ℕ) (price : s.Job → ℕ)
    (hprice : ∀ i ∈ s.plan.requests f, price i ≤ s.dim i ^ 2 * A) :
    ((s.plan.requests f).map price).sum ≤ 2^s.bound * v.d^2 * A := by
  refine (List.sum_le_sum hprice).trans ?_
  rw [List.sum_map_mul_right]
  exact Nat.mul_le_mul_right _ (s.square_sum f)

theorem Switch.pruned_cost (A : ℕ) (price : s.Job → ℕ)
    (hprice : ∀ i ∈ s.prune.plan.requests f,
      0 < s.dim i → s.dim i ≤ v.d → price i ≤ s.dim i ^ 2 * A) :
    s.prune.plan.totalCost f price ≤ s.plan.localCost (Query.induced s.screen f) +
      ((s.plan.requests (Query.induced s.screen f)).map
        fun i => if 0 < s.dim i then 0 else 1).sum + 2^s.bound * v.d^2 * A := by
  unfold Query.totalCost
  rw [← s.screened_cost]
  exact Nat.add_le_add_left (s.prune.child_cost f A price fun i hi =>
    hprice i hi (s.pruned_positive f i hi) (s.prune.small f i hi)) _

end Passive

end Mixed
end GI.LogSquared.Positions
end

