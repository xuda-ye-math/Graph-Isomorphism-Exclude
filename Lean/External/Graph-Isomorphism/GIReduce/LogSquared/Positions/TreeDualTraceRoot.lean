module

public import GIReduce.LogSquared.Positions.TreeDualTraceIteration

@[expose] public section

/-!
# Bound the full nested trace from the original family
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
open Module GI.LogSquared.Models FrameTree
variable {p r d : ℕ} [Fact p.Prime] {Y α : Type} (A : RootFamily p r)
    (j : Cyclic (ZMod p) (Full A.T Y) d α)
    (hs : Group.IsSolvable (perm j.incl).toPerm.range)


variable [Fintype Y] [DecidableEq Y] (K : PanelKit p) (hr : highThreshold ≤ r)

def depth (r : ℕ) := Nat.clog 2 r - 1

def RootFamily.belowCost (Y : Type) [Fintype Y] [DecidableEq Y] :
    DownCost p r A.widthSum (r * A.widthSum / 2) Y :=
  iterateCost K hr (t := threshold) le_rfl
    ((Nat.le_succ _).trans A.count) A.total (depth r) _

theorem RootFamily.belowCost_bound (n : ℕ) :
    GoodCost (Z := Y) (u := r * A.widthSum / 2) (p := p)
      (W := A.widthSum) (r := r) threshold (depth r) n (A.belowCost K hr Y) :=
  iterateCost_bound K hr le_rfl ((Nat.le_succ _).trans A.count) A.total
    (schedule_root r A.widthSum) n

def RootFamily.traceCost : ℕ := by
  classical
  let _ : Fintype (Supported (emptyFamily p r)) := Fintype.ofFinite _
  exact panelCost (z := A.limits) K hr le_rfl (A.below K hr Y)
    (A.belowCost K hr Y) (A.initial j hs)

theorem RootFamily.trace_bound {n : ℕ} (hn : room r A.widthSum (depth r) * d ≤ n) :
    A.traceCost j hs K hr ≤ (fund r A.widthSum n + (depth r + 1)) *
      (d^2 * 2^(ledgerRate threshold * (A.widthSum+r^2))) := by
  classical
  let _ : Fintype (Supported (emptyFamily p r)) := Fintype.ofFinite _
  have h1 := large_positive hr
  have h2 := gate_two hr
  have hM := reserve_root (t := threshold) h1 (A.order_bound.trans A.score_bound)
  have hc := panelCost_bound (z := A.limits) K hr le_rfl (A.below K hr Y)
    (A.belowCost K hr Y) (A.initial j hs) ((Nat.le_succ _).trans A.count) A.total
    (A.belowCost_bound (Y := Y) K hr n) hn (A.tuned j h1) (A.area j) hM
  refine hc.trans (Nat.mul_le_mul_left _ ?_)
  have hw : (A.initial j hs).width ≤ A.widthSum := (A.initial j hs).sum
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by decide : 0 < 2) (Nat.mul_le_mul_left 66 hw)))).trans ?_
  exact ledger_price (t := threshold) h2

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

