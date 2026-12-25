module

public import GIReduce.LogSquared.Positions.TreeDualTraceRoot

@[expose] public section

/-!
# Polynomial dependence on the largest admitted dimension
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

private theorem extra (m k : ℕ) : (m+2)^k + 1 ≤ (m+2)^(k+1) := by
  have hp := Nat.pow_pos (n := k) (show 0 < m+2 by omega)
  rw [pow_succ,Nat.mul_add]
  omega

private theorem leaf_poly (m j : ℕ) :
    1 + (m^2+1)^j * (((m^2)^2+1)^j+1) ≤ (m+2)^(2*j+(4*j+1)+1) := by
  have h : m^2 + 1 ≤ (m+2)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
  have h' : (m^2)^2 + 1 ≤ (m+2)^4 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul]
    exact Nat.pow_lt_pow_left h (by decide)
  have ha := Nat.pow_le_pow_left h j
  have hb := Nat.pow_le_pow_left h' j
  rw [← pow_mul (m+2)] at ha hb
  rw [Nat.add_comm]
  refine (Nat.add_le_add_right (Nat.mul_le_mul ha
    ((Nat.add_le_add_right hb 1).trans (extra m (4*j)))) 1).trans ?_
  rw [← pow_add]
  exact extra m _

theorem leaf_polynomial (m : ℕ) : 1 + leafBound m ≤ (m+2)^182 :=
  leaf_poly m 30

def roomRate := constant Test.familyCap shiftRate

theorem depth_le {r : ℕ} (hr : 2 ≤ r) : depth r + 1 ≤ Nat.clog 2 r := by
  have hc := Nat.clog_pos (by decide : 1 < 2) (show 1 < r from hr)
  unfold depth
  omega

theorem room_bound {r W : ℕ} (hr : 2 ≤ r) :
    room r W (depth r) ≤ 2^(roomRate * (W+r^2)) := by
  have he : shiftBits r W ≤ shiftRate * (W/r.sqrt + 1) := le_rfl
  have h := price_bound (q := 0) Test.familyCap (Nat.zero_le _) (depth_le hr) he
  refine Nat.pow_le_pow_right (by decide) (le_trans ?_ h)
  exact (Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))).trans
    (Nat.le_add_right _ _)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

