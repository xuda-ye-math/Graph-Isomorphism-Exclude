module

public import GIReduce.LogSquared.Positions.TreePassiveRoundScanBound

@[expose] public section

/-!
# Interpolate the log order using the small-section and matrix bounds
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.LogSquared.Models Function Subgroup Discrepancy
variable {T : Type} [Group T] {p w : ℕ}
variable (D : Paired T p w)

include D in
theorem Paired.log_line {b L : ℕ} (hb : Nat.card T ≤ 2^b) (hl : b ≤ L^2) :
    Nat.clog 2 (Nat.card T) ≤ L*w := by
  have he : D.model.dimension ≤ w := by
    refine le_trans ?_ D.model.cost.le
    exact Nat.le_mul_of_pos_right _ (Nat.clog_pos (by decide) Finite.one_lt_card)
  rcases le_total L w with h|h
  · rw [pow_two] at hl
    exact (Nat.clog_le_of_le_pow hb).trans (hl.trans (Nat.mul_le_mul_left _ h))
  exact D.lower.trans (Nat.mul_le_mul_right _ (he.trans h))

theorem Paired.small_bits {k b L : ℕ} (h : D.KernelBound k)
    (hb : Nat.card T ≤ 2^b) (hl : b ≤ L^2) :
    Nat.clog 2 (Nat.card D.position) ≤ pairRate k * L * w := by
  rw [mul_assoc]
  exact (D.orderBits h).trans (Nat.mul_le_mul_left _ (D.log_line hb hl))

theorem Paired.linear_kernel {a k : ℕ} (ha : Nat.card D.q.ker ≤ a*(D.model.dimension+1))
    (hk : a+1 ≤ k) : D.KernelBound k := by
  have hn := D.model.sizes.dimension
  have hf : 2 ≤ Nat.card D.model.field := Finite.one_lt_card
  have high : D.model.dimension + 1 ≤ Nat.card D.model.field ^ D.model.dimension :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hf _)
  have low : a ≤ Nat.card D.model.field ^ (D.model.dimension*a) :=
    Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left hf _).trans
      (Nat.pow_le_pow_right Nat.card_pos (Nat.le_mul_of_pos_left _ (by omega))))
  refine ha.trans ((Nat.mul_le_mul low high).trans ?_)
  rw [← pow_add,← Nat.mul_succ]
  exact Nat.pow_le_pow_right Nat.card_pos (Nat.mul_le_mul_left _ hk)

end Passive

end Mixed
end GI.LogSquared.Positions
end

