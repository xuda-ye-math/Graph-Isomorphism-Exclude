module

public import GIReduce.LogSquared.Positions.TreeDualTraceRates

@[expose] public section

/-!
# Lift a bound on recursive changes to the full frame at its local weight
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

variable (a : FrameData v Z B W u)

def panelCost :=
  frameCost K.main (frameInputs K hr ht go B v.envelope)
    (frameRates K hr ht go cost B v.envelope) v v.start (fun _ => a)

theorem panelCost_bound (hs : s ≤ 2^r) (hW : W ≤ s*r)
    (hc : GoodCost z.t k n cost) (hn : room r W k * v.d ≤ n)
    (hv : v.Tuned) (hq : v.area ≤ scale (32*r) z.t * u)
    (hM : z.M + 1 ≤ scanReserve r W z.t) :
    panelCost K hr ht go cost a ≤ (fund r W n + (k+1)) *
      (frameFactor r W z.t (k+1) u * (v.d^2 * 2^(66*a.width))) := by
  let x := frameRun K.main (frameInputs K hr ht go B v.envelope) v v.start (fun _ => a)
  refine (frameCost_le K.main (frameInputs K hr ht go B v.envelope)
    (frameRates K hr ht go cost B v.envelope)
    (frameRates_within K hr ht go cost (B := B) (E := v.envelope) hs hW hc hn)
    v v.start (fun _ => a)).trans (Nat.mul_le_mul_left _ ?_)
  rw [← a.weight]
  exact frame_budget (a := passiveBase B) (E := shiftBits r W) (k := k)
    x hv hq hM

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

