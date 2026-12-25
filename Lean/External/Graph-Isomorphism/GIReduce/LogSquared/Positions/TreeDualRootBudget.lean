module

public import GIReduce.LogSquared.Positions.TreeDualRootReserve

@[expose] public section

/-!
# A single exponent for the event ledger at the original family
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

def ledgerRate (t : ℕ) :=
  (2*65*32^2 + (treeRate t + 1) + 2) + constant Test.familyCap (treeRate t) + 66

def rootMeter (r W t : ℕ) :=
  fullMeter 0 (scanReserve r W t) (shiftBits r W) (Nat.clog 2 r - 1)
    (scale (32*r) t * (r*W))

theorem gate_two {b r : ℕ} (h : gateCost b ≤ r) : 2 ≤ r :=
  (Nat.le_add_right 2 _).trans h

theorem ledger_price {r W t n : ℕ} (hr : 2 ≤ r) :
    2^(scanReserve r W t + reserve Test.familyCap (shiftBits r W)
      (Nat.clog 2 r - 1 + 1) (scale (32*r) t * (r*W))) * (n^2 * 2^(66*W)) ≤
      n^2 * 2^(ledgerRate t * (W+r^2)) := by
  have hk : Nat.clog 2 r - 1 + 1 ≤ Nat.clog 2 r := by
    have hc := Nat.clog_pos (by decide : 1 < 2) (show 1 < r from hr)
    omega
  have he : shiftBits r W ≤ treeRate t * (W/r.sqrt + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have h := price_bound Test.familyCap (mass_bound (t := t) (R := 32*r) le_rfl
    (le_refl (r*W))) hk he
  rw [mul_left_comm,← pow_add,ledgerRate,add_mul,add_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add (Nat.add_le_add_left h _) (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))))

open Module GI.LogSquared.Models FrameTree
variable {p r d : ℕ} [Fact p.Prime] {Y α : Type} (A : RootFamily p r)
    (j : Cyclic (ZMod p) (Full A.T Y) d α)
    (hs : Group.IsSolvable (perm j.incl).toPerm.range)


variable [Fintype Y] [DecidableEq Y] (K : PanelKit p) (hr : highThreshold ≤ r)

omit [Fintype Y] [DecidableEq Y] in
include hs in
theorem RootFamily.initial_weight :
    (A.input j).weight 0 ≤ d^2 * 2^(66*A.widthSum) := by
  let a := A.initial j hs
  have h := a.weight
  rw [Finset.univ_eq_empty,Finset.sum_empty,Nat.mul_zero] at h
  exact h.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ a.sum)))

theorem RootFamily.ledger :
    (rootMeter r A.widthSum threshold).total (A.run j hs K hr).log.events ≤
      d^2 * 2^(ledgerRate threshold * (A.widthSum+r^2)) := by
  have h2 := gate_two hr
  have h1 : 0 < r := Nat.lt_of_lt_of_le (by decide) h2
  refine le_trans (frame_budget (A.run j hs K hr) (A.tuned j h1) (A.area j)
    (reserve_root (t := threshold) h1 (A.order_bound.trans A.score_bound))) ?_
  exact (Nat.mul_le_mul_left _ (A.initial_weight j hs)).trans (ledger_price h2)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

