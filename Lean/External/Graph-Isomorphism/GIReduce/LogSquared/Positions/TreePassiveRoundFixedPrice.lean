module

public import GIReduce.LogSquared.Positions.TreePassiveCount
public import GIReduce.LogSquared.Positions.TreePassiveRoundAllowance

@[expose] public section

/-!
# A fixed number of changes permits a linear width exponent at every stage
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open FrameTree FrameTree.Levels

def fixedRate (m B H k : ℕ) :=
  (4*Plan.factor m + H + 1)*k + 4*Plan.factor m*(B+1)

theorem fixed_price {E B r W q H : ℕ} (m k : ℕ) (hr : 0 < r)
    (hq : q ≤ B*r^2*W) (he : E ≤ H*W) :
    reserve m E k q ≤ fixedRate m B H k * (W+r^2) := by
  have h1 : 1 ≤ W+r^2 := Nat.le_trans (Nat.pow_pos hr) (Nat.le_add_left _ _)
  have hE := he.trans (Nat.mul_le_mul_left H (Nat.le_add_right W (r^2)))
  have hk : 4*Plan.factor m + E + 1 ≤ (4*Plan.factor m + H + 1)*(W+r^2) := by
    rw [add_mul,add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right _ h1) hE)
      (Nat.le_mul_of_pos_right _ h1)
  unfold reserve fixedRate
  rw [add_mul _ _ (W+r^2),mul_right_comm _ k, mul_assoc (4*Plan.factor m) (B+1)]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hk) (Nat.mul_le_mul_left _ (Levels.root hq))

variable {main : CFSG} {E k : ℕ} {c : Census}

theorem Recorded.fixed_count (h : Recorded main E k c) {B r W H D n : ℕ}
    (hr : 0 < r) (hq : c.mass ≤ B*r^2*W) (he : E ≤ H*W)
    (hw : c.weight ≤ n^2 * 2^(D*W)) :
    let price := n^2 * 2^((fixedRate Test.familyCap B H k+D)*(W+r^2))
    squares c.dimensions ≤ price ∧ c.dimensions.length ≤ price := by
  intro price
  have hs : squares c.dimensions ≤ price := by
    refine h.total.trans ((Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
      (fixed_price Test.familyCap k hr hq he)) hw).trans ?_)
    unfold price
    rw [mul_left_comm,← pow_add,add_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _))
  have hl := list_bound c.dimensions
  rw [List.filter_eq_self.mpr (fun d hd => decide_eq_true (h.positive d hd))] at hl
  exact ⟨hs,hl.1.trans hs⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

