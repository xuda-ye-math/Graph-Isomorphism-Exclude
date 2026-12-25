module

public import GIReduce.LogSquared.Positions.TreePassiveRoundWeight

@[expose] public section

/-!
# Sum complete child frame executions over the actual screened calls
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree
variable {p ℓ : ℕ} [Fact p.Prime] {Y : Type} {z : Limits}
variable [Fintype Y] [DecidableEq Y] (v : Instance p Y z) {a : ℕ}

variable (D : Change v a ℓ)
local notation "land" => D.step.next

def childFactor (W r : ℕ) (m : Meter) :=
  2^(Plan.factor Test.familyCap * ((areaRate 1 + 1)*(W+r^2)+1)) *
    (m.enter + 2^(scanRate 1 * (W+r^2)) * m.leaf + m.gap)

omit [Fintype Y] [DecidableEq Y] in
theorem change_trace (m : Meter) (i : D.step.Job) (hi : 0 < D.step.dim i)
    (x : Execution (land i).child) :
    m.total x.log.events ≤ childFactor v.P.widthSum z.r m * (land i).child.weight m.base := by
  have ht := tuned_panel (land i).child ((land i).code hi)
  have hs := (Nat.le_add_right _ _).trans (D.scan i)
  refine (x.scaled _ ht m).trans ?_
  unfold childFactor
  rw [mul_assoc]
  exact Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Levels.root (D.area i)) 1)))
    (Nat.mul_le_mul_right _ (Nat.add_le_add
      (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hs))) le_rfl))

omit [Fintype Y] [DecidableEq Y] in
theorem change_trace_sum (m : Meter) (f : ∀ i, D.step.value i)
    (x : ∀ i, Execution (land i).child) :
    ((D.step.prune.plan.requests f).map fun i => m.total (x i).log.events).sum ≤
      childFactor v.P.widthSum z.r m *
        (v.d^2 * 2^(indexRate a (dropRate 512) * v.P.widthSum + m.base +
          4 * (widthRate * v.P.widthSum))) := by
  refine (List.sum_le_sum fun i hi =>
    change_trace v D m i (D.step.pruned_positive f i hi) (x i)).trans ?_
  rw [List.sum_map_mul_left]
  exact Nat.mul_le_mul_left _ (change_weight_sum v D m.base f)

end Passive

end Mixed
end GI.LogSquared.Positions
end

