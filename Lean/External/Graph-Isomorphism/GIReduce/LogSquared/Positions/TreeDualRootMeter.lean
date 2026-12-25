module

public import GIReduce.LogSquared.Positions.TreeDualRootSchedule

@[expose] public section

/-!
# Budget every event, including enumerated terminal calls, with one common reserve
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

/-- A terminal event is counted here. Its passive subroutine is charged
separately. The extra H bits pay for all terminal events once along a path. -/
def fullMeter (a H E k q : ℕ) : Meter :=
  ⟨a,1,1,2^(H + reserve Test.familyCap E k (q/2) + E)⟩

variable {a H E k q : ℕ} {z : Limits}

theorem full_factor (h : z.M + 1 ≤ H) :
    (fullMeter a H E k q).factor z ≤ 2^(H + reserve Test.familyCap E k (q/2) + E + 1) := by
  let e := H + reserve Test.familyCap E k (q/2) + E
  have hh : 1 + 2^z.M ≤ 2^e := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (h.trans ((Nat.le_add_right H _).trans (Nat.le_add_right _ _))))
    rw [pow_succ]
    have := Nat.pow_pos (n := z.M) (by decide : 0 < 2)
    omega
  change 1 + 2^z.M * 1 + 2^e ≤ 2^(e+1)
  rw [Nat.mul_one,pow_succ]
  omega

variable {p : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] {v : Instance p Y z}

theorem frame_budget (x : Execution v) (ht : v.Tuned) (hq : v.area ≤ q) (h : z.M + 1 ≤ H) :
    (fullMeter a H E k q).total x.log.events ≤
      2^(H + reserve Test.familyCap E (k+1) q) * v.weight a := by
  refine (x.scaled v ht _).trans ?_
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  refine (Nat.mul_le_mul_left _ (full_factor h)).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := spend Test.familyCap E k hq
  omega

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

