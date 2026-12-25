module

public import GIReduce.LogSquared.Positions.TreeDualRootMeter

@[expose] public section

/-!
# Bound the terminal cutoff for the original and repeated frames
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
variable {r W t R a e u : ℕ}

/-- A common reserve for terminal scans at the original and all later panels. -/
def scanReserve (r W t : ℕ) :=
  (2*65*32^2 + (treeRate t + 1) + 2) * (W + r^2)

theorem reserve_cut (hr : 0 < r) (hR : R ≤ 32*r) (hu : u ≤ r*W)
    (ha : a ≤ 65*u) (he : e ≤ 65 * (32*r)^2) :
    FrameTree.cutoff a (R*(t+1)) e + 1 ≤ scanReserve r W t := by
  have harea : a*(R*(t+1)) ≤ treeRate t * r^2 * W := by
    refine le_trans ((Nat.mul_le_mul_right _ ha).trans_eq
      (Nat.mul_right_comm _ _ _)) (mass_bound hR hu)
  have hrad := FrameTree.Levels.root harea
  have hcap : 2*e ≤ 2*65*32^2*(W+r^2) := by
    refine (Nat.mul_le_mul_left _ he).trans ?_
    rw [mul_pow,← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have hone : 2 ≤ 2*(W+r^2) :=
    Nat.le_mul_of_pos_right _ (Nat.add_pos_right W (Nat.pow_pos hr))
  refine (Nat.add_le_add_right (FrameTree.cutoff_price _ _ _) _).trans ?_
  unfold scanReserve
  rw [add_mul _ 2,add_mul _ (treeRate t + 1)]
  omega

theorem reserve_root {a : ℕ} (hr : 0 < r) (ha : a ≤ r*W) :
    FrameTree.cutoff a (r*(t+1)) (r^2) + 1 ≤ scanReserve r W t := by
  have h : r ≤ 32*r := Nat.le_mul_of_pos_left _ (by decide)
  exact reserve_cut hr h le_rfl (ha.trans (Nat.le_mul_of_pos_left _ (by decide)))
    ((Nat.pow_le_pow_left h 2).trans (Nat.le_mul_of_pos_left _ (by decide)))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

