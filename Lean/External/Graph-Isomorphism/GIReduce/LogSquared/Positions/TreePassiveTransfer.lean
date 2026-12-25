module

public import GIReduce.LogSquared.Positions.TreePassiveSuccessors

@[expose] public section

/-!
# From a recorded frame execution to the reserve for the next product change
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open FrameTree FrameTree.Levels
variable {p : ℕ} [Fact p.Prime] {Y : Type} {z : Limits} (v : Instance p Y z)

variable {a E k q : ℕ}

theorem allocation_factor (a E k q : ℕ) (z : Limits) :
    (allocation a E k q).factor z ≤ 2^(reserve Test.familyCap E k (q/2)+E+1) := by
  simp only [allocation,Meter.factor,mul_zero,add_zero,pow_succ 2 (_+E)]
  have h := Nat.pow_pos (n := reserve Test.familyCap E k (q/2)+E) (by decide : 0 < 2)
  omega

variable [Fintype Y] (x : Execution v) (N : Follow p Y z)

theorem Execution.advance (ht : v.Tuned) (hq : v.area ≤ q)
    (h : ∀ e ∈ x.log.events, ((e.next N).map Bill.weight).sum ≤ 2^E * e.atNode.weight a)
    (hc : ∀ e ∈ x.log.events, ∀ w ∈ e.next N, 2*w.mass ≤ q)
    (ih : ∀ e ∈ x.log.events, ∀ w ∈ e.next N,
      w.work ≤ 2^reserve Test.familyCap E k w.mass * w.weight) :
    (x.log.events.map (Event.work N)).sum ≤
      2^reserve Test.familyCap E (k+1) q * v.weight a := by
  let m := allocation a E k q
  have hsum : (x.log.events.map (Event.work N)).sum ≤ m.total x.log.events :=
    List.sum_le_sum fun e he => e.pay N (h e he) (hc e he) (ih e he)
  refine (hsum.trans (x.scaled v ht m)).trans ?_
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  refine (Nat.mul_le_mul_left _ (allocation_factor a E k q z)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (spend _ _ _ hq)

end Passive

end Mixed
end GI.LogSquared.Positions
end

