module

public import GIReduce.LogSquared.Positions.TreeDualImageMass

@[expose] public section

/-!
# Keep the local width in the parent weight and relax only the transfer exponent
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
open FrameTree.Levels

def shiftRate := 2 * (4*changeRate+3072)
def shiftBits (r W : ℕ) := shiftRate * (W/r.sqrt + 1)

variable {r w W : ℕ}

theorem transfer_bits (hr : 0 < r) (hw : w ≤ W) :
    2 * (((4*changeRate+3072)*w) / r.sqrt) ≤ shiftBits r W := by
  unfold shiftBits shiftRate
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (hw.trans (Nat.lt_mul_div_succ _ (Nat.sqrt_pos.mpr hr)).le)

variable {p u m : ℕ} [Fact p.Prime] {α Z : Type}
    (l : Level p r w u Z α (levelLimit r w * m))

theorem Level.transfer_local (cost : l.round.index → ℕ) (R t c : ℕ)
    (reply : ∀ i, l.round.answer i) (hr : 0 < r) (hw : w ≤ W) :
    (((l.round.program.requests reply).map (l.frameRecord cost R t c)).map Bill.weight).sum ≤
      2^(shiftBits r W) * (m^2 * 2^(c*w)) := by
  rw [List.map_map]
  have h := l.transfer_weight cost c reply
  rw [List.map_map] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (transfer_bits hr hw)))

def treeRate (t : ℕ) := scale 32 t + shiftRate

theorem mass_bound {R t u : ℕ} (hR : R ≤ 32*r) (hu : u ≤ r*W) :
    scale R t * u ≤ treeRate t * r^2 * W := by
  have h : scale R t ≤ scale 32 t * r := by
    unfold scale
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hR)).trans_eq ?_
    ring
  refine (Nat.mul_le_mul h hu).trans ?_
  rw [← Nat.mul_assoc,pow_two,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.le_add_right _ _)))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

