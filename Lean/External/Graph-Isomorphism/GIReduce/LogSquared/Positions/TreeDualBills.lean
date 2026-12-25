module

public import GIReduce.LogSquared.Positions.TreeDualRemainder

@[expose] public section

/-!
# Global index and center costs from local split estimates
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

theorem product_bits {I : Type} [Fintype I] {x : ℕ} {a : I → ℕ}
    (h : x ≤ ∏ i, a i) : Nat.clog 2 x ≤ ∑ i, Nat.clog 2 (a i) := by
  apply Nat.clog_le_of_le_pow
  rw [← Finset.prod_pow_eq_pow_sum]
  exact h.trans (Finset.prod_le_prod fun i _ => Nat.le_pow_clog (by decide) _)

theorem joint_bills {I : Type} [Fintype I] {x y r c : ℕ} {a z m w : I → ℕ}
    (hx : x ≤ ∏ i, a i) (hy : y ≤ ∏ i, z i * m i)
    (ha : ∀ i, 0 < a i) (hm : ∀ i, 0 < m i)
    (hl : ∀ i, r.sqrt * Nat.clog 2 (a i * m i) ≤ c * w i) :
    r.sqrt * Nat.clog 2 x ≤ c * ∑ i, w i ∧
    r.sqrt * Nat.clog 2 y ≤ r.sqrt * (∑ i, Nat.clog 2 (z i)) + c * ∑ i, w i := by
  have h : r.sqrt * (∑ i, Nat.clog 2 (a i*m i)) ≤ c * ∑ i, w i := by
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hl i
  constructor
  · apply le_trans _ h
    exact Nat.mul_le_mul_left _ (product_bits (hx.trans
      (Finset.prod_le_prod fun i _ => Nat.le_mul_of_pos_right _ (hm i))))
  refine le_trans ?_ (Nat.add_le_add_left h _)
  rw [← mul_add,← Finset.sum_add_distrib]
  apply Nat.mul_le_mul_left
  refine (product_bits hy).trans (Finset.sum_le_sum fun i _ => ?_)
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) ((Nat.le_mul_of_pos_left _ (ha i)).trans
    (Nat.le_pow_clog (by decide) _))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

