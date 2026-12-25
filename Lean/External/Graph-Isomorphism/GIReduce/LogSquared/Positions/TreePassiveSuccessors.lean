module

public import GIReduce.LogSquared.Positions.TreePassiveScale
public import GIReduce.LogSquared.Positions.TreeVisits

@[expose] public section

/-!
# Successors are charged only at recorded residual comparisons
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open FrameTree FrameTree.Levels
variable {p : ℕ} [Fact p.Prime] {Y : Type} {z : Limits} (v : Instance p Y z)

variable {a E k q : ℕ}

abbrev Follow (p : ℕ) [Fact p.Prime] (Y : Type) (z : Limits) :=
  ∀ w : Instance p Y z, Task (named w.P.L w.q.incl) (perm w.q.incl) z.t → List Bill

variable (N : Follow p Y z)

def Event.next : Event p Y z → List Bill
  | .residual w t => N w t
  | _ => []

def Event.localSquare : Event p Y z → ℕ
  | .enter w => w.d^2
  | _ => 0

def Event.work (e : Event p Y z) :=
  e.localSquare + ((e.next N).map Bill.work).sum

theorem Instance.squared (a : ℕ) : v.d^2 ≤ v.weight a :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))

def allocation (a E k q : ℕ) : Meter :=
  ⟨a,1,0,2^(reserve Test.familyCap E k (q/2)+E)⟩

theorem Event.pay (e : Event p Y z)
    (h : ((e.next N).map Bill.weight).sum ≤ 2^E * e.atNode.weight a)
    (hc : ∀ w ∈ e.next N, 2*w.mass ≤ q)
    (ih : ∀ w ∈ e.next N, w.work ≤ 2^reserve Test.familyCap E k w.mass * w.weight) :
    e.work N ≤ (allocation a E k q).price e := by
  cases e with
  | enter w =>
    simpa only [Event.work,localSquare,Event.next,List.map_nil,List.sum_nil,add_zero,
      allocation,Meter.price,one_mul] using w.squared a
  | terminal => exact Nat.zero_le _
  | residual w t =>
    let c := reserve Test.familyCap E k (q/2)
    have hn : ((N w t).map Bill.work).sum ≤ 2^c * ((N w t).map Bill.weight).sum := by
      rw [← List.sum_map_mul_left]
      exact List.sum_le_sum fun u hu => (ih u hu).trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) (mono _ _ _ (by have := hc u hu; omega))))
    change 0 + ((N w t).map Bill.work).sum ≤ 2^(c+E) * w.weight a
    rw [zero_add,pow_add,Nat.mul_assoc]
    exact hn.trans (Nat.mul_le_mul_left _ h)

end Passive

end Mixed
end GI.LogSquared.Positions
end

