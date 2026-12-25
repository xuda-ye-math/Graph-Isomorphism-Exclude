module

public import GIReduce.LogSquared.Positions.TreeDualTraceGap

@[expose] public section

/-!
# Install the prices for the same changes and terminal jobs as the answer procedure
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
variable {p r u W : ℕ} [Fact p.Prime] {O Z Y : Type} [Fintype O] {z : Limits}
    {B : O → PassiveFactor p r} {v : Instance p Y z}


variable {k n s : ℕ} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    [Fintype (Supported B)] (K : PanelKit p) (hr : highThreshold ≤ r)
    (ht : 64 * Named.orderRate ≤ z.t) (go : Down p r W (u/2) Z)
    (cost : DownCost p r W (u/2) Z)

def passiveBase (B : O → PassiveFactor p r) := 66 * ∑ i, passiveWidth (B i)

def frameRates (B : O → PassiveFactor p r) [Fintype (Supported B)] (E : Envelope Y) :
    Prices (frameInputs K hr ht go B E) := fun w _ hp a =>
  { terminal := fun g => FrameData.terminalCost a K (large_positive hr) g
    residual := fun j he => w.d^2 + cost (FrameData.sum a) hp
      (FrameData.change a j K hr ht (K.work w hp).1 (K.work w hp).2 he) }

private theorem gap_add {x y F k M d : ℕ} (hd : d ≤ M) (hx : x ≤ y)
    (hy : y ≤ (F + k) * M) : d + x ≤ (F + (k+1)) * M := by
  rw [← Nat.add_assoc,Nat.succ_mul,Nat.add_comm _ M]
  exact Nat.add_le_add hd (hx.trans hy)

theorem frameRates_within {E : Envelope Y} (hs : s ≤ 2^r) (hW : W ≤ s*r)
    (hc : GoodCost z.t k n cost) (hn : room r W k * E.size ≤ n)
    (w : Instance p Y z) (h : E.Allows w) (hp : 0 < w.d) (a : FrameData w Z B W u) :
    Within (frameRates K hr ht go cost B E w h hp a)
      (panelMeter (passiveBase B) r W z.t k u) (fund r W n + (k+1)) := by
  have hd := (Nat.mul_le_mul_left _ h.1).trans hn
  have right : w.d^2 ≤ w.weight (passiveBase B) :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  constructor
  · change w.d^2 ≤ _ * (1 * w.weight _)
    rw [one_mul]
    exact right.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  · intro g
    change a.terminalCost K (large_positive hr) g ≤ _ * (1 * w.weight _)
    rw [one_mul]
    exact (a.terminalCost_bound K (large_positive hr) g hs hW
      ((Nat.le_mul_of_pos_left _ (room_pos _ _ _)).trans hd)).trans
        (Nat.mul_le_mul (Nat.le_add_right _ _) right)
  · intro j he
    let l := a.change j K hr ht (K.work w hp).1 (K.work w hp).2 he
    refine gap_add (right.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))))
      (hc a.sum hp l hd) ?_
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (panelFactor _) a.weight.symm.le)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

