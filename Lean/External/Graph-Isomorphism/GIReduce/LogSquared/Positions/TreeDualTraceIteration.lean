module

public import GIReduce.LogSquared.Positions.TreeDualTraceSum

@[expose] public section

/-!
# Close the cost recurrence along the same schedule as the solver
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
open Function Module GI.LogSquared.Models
variable {p r s W t : ℕ} [Fact p.Prime] {Z : Type} [Fintype Z] [DecidableEq Z]
    (K : PanelKit p) (hr : highThreshold ≤ r) (ht : 64 * Named.orderRate ≤ t)
    (hs : s ≤ 2^r) (hW : W ≤ s*r)


def iterateCost : ∀ (_ u : ℕ), DownCost p r W u Z
  | 0, _ => by
    classical
    intro _ _ l
    let _ : Fintype (Supported l.B) := Fintype.ofFinite _
    exact l.finishCost K (large_positive hr)
  | k+1, u => by
    intro hw _ l
    exact roundCost K hr ht hs hW hw l
      (iterateLevels K hr ht hs hW k (u/2)) (iterateCost k (u/2))

private theorem slack (d x y z : ℕ) : d^2 ≤ 2^x * 2^y * (d^2 * 2^z) :=
  (Nat.le_mul_of_pos_right _ (Nat.pow_pos (n := z) (by decide : 0 < 2))).trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))))

theorem iterateCost_bound {k u : ℕ} (sch : Schedule r W k u) (n : ℕ) :
    GoodCost (p := p) (Z := Z) (r := r) (W := W) (u := u)
      t k n (iterateCost K hr ht hs hW k u) := by
  induction k generalizing u with
  | zero =>
    classical
    intro w d α hw hd l hn
    simp only [iterateCost]
    let _ : Fintype (Supported l.B) := Fintype.ofFinite _
    rw [room_zero] at hn
    rw [Nat.add_zero]
    refine (l.finishCost_bound K (large_positive hr) hs hw hW sch.cutoff hn).trans
      (Nat.mul_le_mul_left _ ?_)
    unfold frameFactor
    exact slack d _ _ _
  | succ k ih =>
    intro w d α hw hd l hn
    simp only [iterateCost]
    exact roundCost_bound K hr ht hs hW hw l (iterateLevels K hr ht hs hW k (u/2))
      (iterateCost K hr ht hs hW k (u/2)) sch.current (ih sch.next) hn

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

