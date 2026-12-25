module

public import GIReduce.LogSquared.Positions.TreeDualTraceNormalize

@[expose] public section

/-!
# A linear exponent in total width plus squared radius for the nested comparison trace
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

private theorem joint_price {x y A B d S j : ℕ} (hx : x ≤ 2^(A*S) * (d+2)^j)
    (hy : y ≤ d^2 * 2^(B*S)) :
    x*y ≤ 2^((A+B)*S) * (d+2)^(j+2) := by
  refine (Nat.mul_le_mul hx (hy.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.le_add_right _ 2) 2)))).trans_eq ?_
  rw [add_mul,pow_add,pow_add _ j,Nat.mul_comm ((d+2)^2),mul_mul_mul_comm]

def traceRate (t : ℕ) := fundRate stopRate roomRate + ledgerRate t

open Module GI.LogSquared.Models FrameTree
variable {p r d : ℕ} [Fact p.Prime] {Y α : Type} (A : RootFamily p r)
    (j : Cyclic (ZMod p) (Full A.T Y) d α)
    (hs : Group.IsSolvable (perm j.incl).toPerm.range)


variable [Fintype Y] [DecidableEq Y] (K : PanelKit p) (hr : highThreshold ≤ r)

theorem RootFamily.trace_price :
    A.traceCost j hs K hr ≤ 2^(traceRate threshold * (A.widthSum+r^2)) * (d+2)^184 := by
  rw [traceRate]
  exact (A.trace_bound j hs K hr le_rfl).trans
    (joint_price (fund_bound (W := A.widthSum) (gate_two hr) d) le_rfl)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

