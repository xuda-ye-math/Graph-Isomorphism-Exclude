module

public import GIReduce.LogSquared.Positions.TreeForest

@[expose] public section

/-!
# A linear exponent in inherited width plus the square of the maximum width
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace FrameTree
namespace Levels

theorem steps (r : ℕ) : Nat.clog 2 r ≤ 2 * r.sqrt := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.mul_comm,pow_mul]
  exact (Nat.lt_succ_sqrt' _).le.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self 2)

theorem root {q r W B : ℕ} (hq : q ≤ B*r^2*W) :
    q.sqrt ≤ (B+1)*(W+r^2) := by
  have hl : q.sqrt ≤ B*r^2+W := by
    by_contra! he
    have hh : B*r^2*W ≤ (B*r^2+W)*(B*r^2+W) :=
      Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have ht := Nat.mul_lt_mul_of_lt_of_lt he he
    exact (Nat.not_lt_of_ge (((Nat.sqrt_le q).trans hq).trans hh)) ht
  exact hl.trans (by nlinarith)

def constant (m B : ℕ) :=
  (4 * Plan.factor m + 1)*2 + 2*B + 4*Plan.factor m*(B+1)

theorem price_bound {q r W B k E : ℕ} (m : ℕ)
    (hq : q ≤ B*r^2*W) (hk : k ≤ Nat.clog 2 r)
    (he : E ≤ B*(W/r.sqrt + 1)) :
    reserve m E k q ≤ constant m B * (W+r^2) := by
  have hs : r.sqrt ≤ r^2 := (Nat.sqrt_le_self r).trans (by nlinarith)
  have hkr := hk.trans (steps r)
  have hk' : k ≤ 2*(W+r^2) := by omega
  have hx : E*k ≤ 2*B*(W+r^2) := by
    refine (Nat.mul_le_mul he hkr).trans ?_
    have hl : (W/r.sqrt+1)*r.sqrt ≤ W+r^2 := by
      rw [Nat.succ_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) hs
    exact le_trans (by exact le_of_eq (by ring) : B*(W/r.sqrt+1)*(2*r.sqrt) ≤
      2*B*((W/r.sqrt+1)*r.sqrt)) (Nat.mul_le_mul_left _ hl)
  have hy := Nat.mul_le_mul_left (4*Plan.factor m+1) hk'
  have hz := Nat.mul_le_mul_left (4*Plan.factor m) (root hq)
  unfold reserve constant
  nlinarith

theorem iterations {m E k r B W c n : ℕ} {z : Bill} (h : Run m E k z)
    (hq : z.mass ≤ B*r^2*W) (hk : k ≤ Nat.clog 2 r)
    (he : E ≤ B*(W/r.sqrt + 1)) (hw : z.weight ≤ n^2*2^(c*W)) :
    z.work ≤ n^2 * 2^((constant m B+c)*(W+r^2)) := by
  refine (total h).trans ((Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
    (price_bound m hq hk he)) hw).trans ?_)
  rw [mul_left_comm,← pow_add,add_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _))

end Levels

end FrameTree

end Mixed
end GI.LogSquared.Positions
end

