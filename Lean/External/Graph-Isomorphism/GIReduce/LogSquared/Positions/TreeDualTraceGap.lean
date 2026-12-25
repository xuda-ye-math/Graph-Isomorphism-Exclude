module

public import GIReduce.LogSquared.Positions.TreeDualTraceLeaf

@[expose] public section

/-!
# Record the dimension headroom and the residual allowance at each depth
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
variable {p r u W k n t : ℕ} [Fact p.Prime] {Z : Type}

abbrev DownCost (p r W u : ℕ) [Fact p.Prime] (Z : Type) :=
  ∀ {w d : ℕ} {α : Type}, w ≤ W → 0 < d →
    Level p r w u Z α (levelLimit r w * d) → ℕ

def room (r W k : ℕ) := 2^(shiftBits r W * (k+1))

def frameFactor (r W t k u : ℕ) :=
  2^(scanReserve r W t + reserve Test.familyCap (shiftBits r W) k (scale (32*r) t * u))

def GoodCost (t k n : ℕ) (cost : DownCost p r W u Z) : Prop :=
  ∀ {w d : ℕ} {α : Type} (hw : w ≤ W) (hd : 0 < d)
    (l : Level p r w u Z α (levelLimit r w * d)), room r W k * d ≤ n →
    cost hw hd l ≤ (fund r W n + k) *
      ((frameFactor r W t k u * 2^(shiftBits r W)) * (d^2 * 2^(66*w)))

def panelMeter (a r W t k u : ℕ) :=
  fullMeter a (scanReserve r W t) (shiftBits r W) k (scale (32*r) t * u)

theorem panelFactor (a : ℕ) :
    frameFactor r W t k (u/2) * 2^(shiftBits r W) ≤ (panelMeter a r W t k u).gap := by
  have h : scale (32*r) t * (u/2) ≤ scale (32*r) t * u / 2 := by
    apply Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr
    rw [Nat.mul_assoc,Nat.mul_comm _ 2]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  rw [frameFactor,← pow_add]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_right (Nat.add_le_add_left (FrameTree.Levels.mono _ _ _ h) _) _)

theorem room_pos (r W k : ℕ) : 0 < room r W k := Nat.pow_pos (by decide)

theorem room_zero (r W : ℕ) : room r W 0 = 2^(shiftBits r W) := by
  rw [room,Nat.mul_one]

theorem room_step (r W k : ℕ) : room r W (k+1) = room r W k * 2^(shiftBits r W) := by
  rw [room,room,Nat.mul_succ _ (k+1),pow_add]

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

