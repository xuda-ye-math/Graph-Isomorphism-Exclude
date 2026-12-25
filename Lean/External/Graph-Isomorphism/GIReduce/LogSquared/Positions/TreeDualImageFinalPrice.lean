module

public import GIReduce.LogSquared.Positions.TreeDualImageLeafWork
public import GIReduce.LogSquared.Positions.TreeDualImageLocal
public import GIReduce.LogSquared.Positions.TreeDualPassiveRadius

@[expose] public section

/-!
# Absorb the last change of product and enumeration at the height cutoff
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
variable {r w W u s : ℕ}

theorem envelope_last (r W : ℕ) : envelope (r*W) (Nat.clog 2 r) ≤ W := by
  apply Nat.div_le_of_le_mul
  exact Nat.mul_le_mul_right W (Nat.le_pow_clog (by decide) r)

def stopRate := shiftRate + 65 + 9*endRate

private theorem combine_final (d B e a u S x r W : ℕ)
    (hx : 2*x ≤ a*(W+r^2)) (hu : u ≤ W) (he : B ≤ 9*(W+r^2))
    (hs : S = a + 65 + 9*e) :
    (2^x*d)^2 * 2^(65*u + e*B) ≤ d^2 * 2^(S * (W+r^2)) := by
  have hb := Nat.mul_le_mul_left e he
  have ha := Nat.mul_le_mul_left 65 (hu.trans (Nat.le_add_right W (r^2)))
  rw [mul_pow,← pow_mul,Nat.mul_comm x 2,Nat.mul_comm _ (d^2),mul_assoc,← pow_add]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  conv_rhs => rw [hs,add_mul,add_mul,add_assoc,mul_assoc 9,Nat.mul_left_comm 9]
  exact Nat.add_le_add hx (Nat.add_le_add ha hb)

theorem final_bound (d : ℕ) (hr : 0 < r) (hs : s ≤ 2^r) (hw : w ≤ W)
    (hW : W ≤ s*r) (hu : u ≤ W) :
    finalCharge r w u (levelLimit r w * d) ≤ d^2 * 2^(stopRate * (W+r^2)) := by
  have hshift : 2 * (((4*changeRate+3072)*w) / r.sqrt) ≤ shiftRate * (W+r^2) :=
    (transfer_bits hr hw).trans (Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.div_le_self _ _) (Nat.pow_pos hr)))
  have hwidth : w + (terminalRadius r w)^2 ≤ 9*(W+r^2) :=
    (Nat.add_le_add hw (terminal_square hr hs (hw.trans hW))).trans (by omega)
  exact combine_final d _ endRate shiftRate u stopRate _ r W hshift hu hwidth rfl

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

