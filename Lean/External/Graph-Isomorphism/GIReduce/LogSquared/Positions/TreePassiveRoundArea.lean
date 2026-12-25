module

public import GIReduce.LogSquared.Positions.TreePassiveRoundEighthRoot

@[expose] public section

/-!
# Substitute the integer eighth-root bounds before applying the cutoff
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open FrameTree

def radiusRate := widthRate + 33

theorem radius_bounds {r : ℕ} (hr : 0 < r) :
    r ≤ nextRadius r ∧ nextRadius r ≤ radiusRate * r := by
  have h := Nat.le_mul_of_pos_right widthRate hr
  unfold radiusRate nextRadius
  rw [add_mul]
  omega

def areaRate (k : ℕ) := pairRate k * widthRate * radiusRate * 512

theorem area_bound {r t A k W : ℕ} (hr : 0 < r)
    (ht : t^7*(t+1) ≤ 512*r)
    (ha : A ≤ pairRate k * t^7 * (widthRate * W)) :
    A*(nextRadius r*(t+1)) ≤ areaRate k*r^2*W := by
  refine (Nat.mul_le_mul ha (Nat.mul_le_mul_right _ (radius_bounds hr).2)).trans ?_
  calc
    _ = pairRate k * widthRate * radiusRate * r * W * (t^7*(t+1)) := by ring
    _ ≤ pairRate k * widthRate * radiusRate * r * W * (512*r) :=
      Nat.mul_le_mul_left _ ht
    _ = _ := by unfold areaRate; ring

def scanRate (k : ℕ) := 6*pairRate k*65536 + (areaRate k + 1) + 1

theorem cutoff_bound {r t A k W b : ℕ} (hr : 0 < r)
    (hb : b ≤ 65536*r^2) (ht : t*b ≤ 65536*r^2)
    (ha : A*(nextRadius r*(t+1)) ≤ areaRate k*r^2*W) :
    cutoff A (nextRadius r*(t+1)) (pairRate k*b) + 4*t*(pairRate k*b) ≤
      scanRate k*(W+r^2) := by
  have he := cutoff_price A (nextRadius r*(t+1)) (pairRate k*b)
  have hx := Levels.root ha
  have h1 := Nat.mul_le_mul_left (2*pairRate k) hb
  have h2 := Nat.mul_le_mul_left (4*pairRate k) ht
  have hn : 1 ≤ r^2 := Nat.pow_pos hr
  unfold scanRate
  nlinarith only [he,hx,h1,h2,hn,Nat.zero_le W,Nat.zero_le (pairRate k * W)]

end Passive

end Mixed
end GI.LogSquared.Positions
end

