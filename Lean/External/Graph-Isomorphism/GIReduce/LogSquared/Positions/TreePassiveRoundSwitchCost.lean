module

public import GIReduce.LogSquared.Positions.TreePassiveRoundResolvedState
public import GIReduce.LogSquared.Positions.TreePassiveRoundScreened

@[expose] public section

/-!
# Quantitative guarantees on the same switch that answers the transporter
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree
variable {p ℓ : ℕ} [Fact p.Prime] {Y : Type} {z : Limits}
variable [Fintype Y] [DecidableEq Y] (v : Instance p Y z) (a : ℕ)

structure Change (ℓ : ℕ) where
  step : Switch (panelEncoding p ℓ) v (pairRate 1)
  index : step.bound ≤ indexRate a (dropRate 512) * v.P.widthSum
  area : ∀ i, (step.next i).child.area ≤ areaRate 1 * z.r^2 * v.P.widthSum
  scan : ∀ i, (step.next i).limits.M + 4*z.t*(step.next i).limits.a ≤
    scanRate 1 * (v.P.widthSum + z.r^2)
  width : ∀ i, (step.next i).child.P.widthSum ≤ widthRate * v.P.widthSum
  period : ∀ i, (∑ j, (step.next i).child.P.w j) ≤ 2 * (widthRate * v.P.widthSum)
  radius : ∀ i, (step.next i).limits.r ≤ radiusRate*z.r
  scale : ∀ i (h : 0 < (step.next i).child.d),
    ((step.next i).code h).radius = radiusRate*a

variable (D : Change v a ℓ)

omit [Fintype Y] [DecidableEq Y] in
theorem change_budget (f : ∀ i, D.step.value i) :
    (((D.step.prune.plan.requests f).map D.step.dim).sum ≤
      2^(indexRate a (dropRate 512) * v.P.widthSum) * v.d) ∧
    ∀ i ∈ D.step.prune.plan.requests f, 0 < D.step.dim i ∧ D.step.dim i ≤ v.d := by
  refine ⟨(D.step.screened_sum f).trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) D.index)),?_⟩
  exact fun i hi => ⟨D.step.pruned_positive f i hi,D.step.prune.small f i hi⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

