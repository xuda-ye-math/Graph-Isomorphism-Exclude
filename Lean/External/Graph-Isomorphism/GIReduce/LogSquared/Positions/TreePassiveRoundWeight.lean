module

public import GIReduce.LogSquared.Positions.TreePassiveRoundCompleteChange
public import GIReduce.LogSquared.Positions.TreePassiveRoundTight

@[expose] public section

/-!
# Transfer the actual period weights along the screened positive requests
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree
variable {p ℓ : ℕ} [Fact p.Prime] {Y : Type} {z : Limits}
variable [Fintype Y] [DecidableEq Y] (v : Instance p Y z) {a : ℕ}

private theorem transfer {i j : ℕ} (h : i ≤ j) (d c w : ℕ) :
    2^i * d^2 * 2^(c+w) ≤ d^2 * 2^(j+c+w) := by
  rw [Nat.add_assoc j, pow_add 2 j, ← mul_assoc (d^2), mul_comm (d^2)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) h))

variable (D : Change v a ℓ)

omit [Fintype Y] [DecidableEq Y] in
theorem change_weight (c₀ : ℕ) (i : D.step.Job) :
    (D.step.next i).child.weight c₀ ≤ D.step.dim i ^ 2 *
      2^(c₀ + 4 * (widthRate * v.P.widthSum)) := by
  unfold Instance.weight mass
  rw [← Finset.mul_sum]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.add_le_add_left
  refine (Nat.mul_le_mul_left 2 (D.period i)).trans ?_
  rw [← mul_assoc]
  exact le_rfl

omit [Fintype Y] [DecidableEq Y] in
theorem change_weight_sum (c₀ : ℕ) (f : ∀ i, D.step.value i) :
    ((D.step.prune.plan.requests f).map fun i => (D.step.next i).child.weight c₀).sum ≤
      v.d^2 * 2^(indexRate a (dropRate 512) * v.P.widthSum + c₀ +
        4 * (widthRate * v.P.widthSum)) := by
  refine (D.step.prune.child_cost f _ _ (fun i _ => change_weight v D c₀ i)).trans ?_
  exact transfer D.index _ _ _

end Passive

end Mixed
end GI.LogSquared.Positions
end

