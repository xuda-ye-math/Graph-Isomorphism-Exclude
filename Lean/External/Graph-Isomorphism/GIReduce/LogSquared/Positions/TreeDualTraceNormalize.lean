module

public import GIReduce.LogSquared.Positions.TreeDualTracePolynomial

@[expose] public section

/-!
# Absorb the depth and all intermediate dimensions into the width exponent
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

private theorem trace_inflate {m d b : ℕ} (h : m ≤ 2^b * d) (j : ℕ) :
    (m+2)^j ≤ 2^(b*j) * (d+2)^j := by
  have hl : m+2 ≤ 2^b * (d+2) := by
    rw [Nat.mul_add]
    exact Nat.add_le_add h (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  rw [pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left hl _

private theorem absorb {x y a b S : ℕ} (hS : 0 < S) (hx : x ≤ 2^(a*S) * b)
    (hb : 0 < b) (hy : y ≤ 2*S) : x+y ≤ 2^((a+3)*S)*b := by
  have hh : 2^(a*S) * b ≤ 2^((a+2)*S)*b :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  have hi : y ≤ 2^((a+2)*S)*b := by
    refine (show y < 2^y from Nat.lt_two_pow_self).le.trans ?_
    exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (hy.trans (Nat.mul_le_mul_right _ (Nat.le_add_left 2 a)))).trans
        (Nat.le_mul_of_pos_right _ hb)
  refine (Nat.add_le_add (hx.trans hh) hi).trans ?_
  rw [← two_mul,← Nat.mul_assoc,← pow_succ']
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.succ_mul (a+2)]
  omega

def fundRate (a b : ℕ) := a + b * 182 + 3

private theorem normalize {d D S m b B k j L : ℕ} (hS : 0 < S) (hk : k ≤ 2*S)
    (hm : m ≤ 2^(b*S)) (hl : L ≤ (m*d+2)^j) (hD : D = (d+2)^j) :
    2^(B*S) * L + k ≤ 2^((B+b*j+3)*S)*D := by
  subst D
  refine absorb hS ?_ (Nat.pow_pos (by omega)) hk
  have h := trace_inflate (Nat.mul_le_mul_right d hm) j
  refine (Nat.mul_le_mul_left _ (hl.trans h)).trans_eq ?_
  rw [← Nat.mul_assoc,← pow_add,add_mul B,Nat.mul_right_comm b]

private theorem depth_square {r W : ℕ} (hr : 2 ≤ r) : depth r + 1 ≤ 2*(W+r^2) :=
  (depth_le hr).trans ((steps r).trans (Nat.mul_le_mul_left 2
    ((Nat.sqrt_le_self r).trans ((show r ≤ r^2 by nlinarith).trans (Nat.le_add_left _ _)))))

private theorem fund_expanded {r W : ℕ} (hr : 2 ≤ r) (d : ℕ) :
    2^(stopRate * (W+r^2)) * (1 + leafBound (room r W (depth r)*d)) + (depth r + 1) ≤
      2^((stopRate + roomRate * 182 + 3) * (W+r^2)) * (d+2)^182 :=
  normalize (B := stopRate) (d := d) (j := 182)
    (Nat.add_pos_right _ (Nat.pow_pos (by omega : 0 < r))) (depth_square hr)
    (room_bound hr) (leaf_polynomial _) rfl

theorem fund_bound {r W : ℕ} (hr : 2 ≤ r) (d : ℕ) :
    fund r W (room r W (depth r) * d) + (depth r + 1) ≤
      2^(fundRate stopRate roomRate * (W+r^2)) * (d+2)^182 := by
  rw [fund,fundRate]
  exact fund_expanded hr d

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

