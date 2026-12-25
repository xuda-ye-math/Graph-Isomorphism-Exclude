module

public import GIReduce.LogSquared.Positions.TreeDualSocleOne
public import GITheory.LogSquared.Positions.MixedPrice

@[expose] public section

/-!
# A uniform integer threshold for the three large-component comparisons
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

def normalCost := 2 * Named.countRate + CFSG.Scale.outerPower * LayerCharge.rate
def lettersCost := 54 * (9 * RankLayer.exponent)
def scanCost := 2 * dropRate 512
def highCost := normalCost + lettersCost + scanCost

def gateCost (K : ℕ) := 2 + K^4 * 2^66

def highThreshold := gateCost highCost

theorem fourth_room {r K : ℕ} (hr : 2 ≤ r) (hk : K^4 * 2^66 ≤ r) :
    K * (Nat.clog 2 (r+2))^2 * r ≤ sectionBits r := by
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  refine le_trans ?_ (Nat.find_spec (seventh_exists r))
  rw [mul_pow,mul_pow,← pow_mul]
  have hu : Nat.clog 2 (r+2) ^ 8 ≤ 2^66 * r :=
    (Mixed.eighth r).trans ((Nat.mul_le_mul_left (2^65) (by omega : r+2 ≤ 2*r)).trans_eq
      (by rw [← mul_assoc]; rfl))
  calc
    _ ≤ K^4 * (2^66*r) * r^4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)
    _ ≤ r*r*r^4 := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)
    _ = r^6 := by ring
    _ ≤ r^7 := Nat.pow_le_pow_right (by omega) (by decide)

theorem high_room {r K C : ℕ} (hr : gateCost C ≤ r) (hk : K ≤ C) :
    K * (Nat.clog 2 (r+2))^2 * r ≤ sectionBits r := by
  unfold gateCost at hr
  have h := Nat.le_trans (Nat.le_add_left (C^4*2^66) 2) hr
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)).trans
    (fourth_room ((Nat.le_add_right 2 (C^4*2^66)).trans hr) h)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

