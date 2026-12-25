module

public import GIReduce.LogSquared.Positions.TreePassiveDescent
public import GIReduce.LogSquared.Positions.TreePrice

@[expose] public section

/-!
# Apply the integer cutoff to the executed recursion on changing panels
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open FrameTree FrameTree.Levels
variable {p : ℕ} [Fact p.Prime] {Y : Type} {z : Limits} (v : Instance p Y z)

def Instance.active := ∑ i, v.P.u i

def Instance.area := v.active * (z.r * (z.t+1))

def Instance.Tuned := 1 ≤ z.r ∧ v.area.sqrt+1 ≤ z.M

theorem Instance.tuned_of_cut (hr : 1 ≤ z.r)
    (hc : z.M = cutoff v.active (z.r*(z.t+1)) z.a) : v.Tuned :=
  ⟨hr,hc.symm ▸ le_max_right _ _⟩

theorem Instance.scale (h : v.Tuned) (c₀ : ℕ) :
    v.budget c₀ ≤ 2^(Plan.factor Test.familyCap * (v.area.sqrt+1)) * v.weight c₀ := by
  refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_)
  change (pairBits z.r z.t Test.familyCap + 4) * (2*v.active/z.M) ≤ _
  refine (Nat.mul_le_mul_right _ (price z.t Test.familyCap z.r h.1)).trans ?_
  rw [Nat.mul_assoc]
  refine (Nat.mul_le_mul_left _ (depth_price (a := v.active) (v := z.r*(z.t+1)) h.2)).trans_eq ?_
  unfold Plan.factor Instance.area
  ring

variable [Fintype Y] (x : Execution v)

theorem Execution.scaled (h : v.Tuned) (m : Meter) :
    m.total x.log.events ≤ 2^(Plan.factor Test.familyCap * (v.area.sqrt+1)) *
      (m.factor z * v.weight m.base) :=
  (x.paid m).trans ((Nat.mul_le_mul_left _ (v.scale h m.base)).trans_eq (mul_left_comm _ _ _))

end Passive

end Mixed
end GI.LogSquared.Positions
end

