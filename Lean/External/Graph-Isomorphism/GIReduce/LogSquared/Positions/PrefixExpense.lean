module

public import GIReduce.LogSquared.Positions.PrefixNode

@[expose] public section

/-!
# The extra prefix levels fit the mixed scalar budget
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart

def requestsPerCell (u r : ℕ) := 48^u*(2^(14*r^2)*rowCap u r + workLimit u r + 1)

theorem work_le (u r : ℕ) :
    workLimit u r ≤ 2^((32+2*extra)*(r^2+(u+2))) := by
  let e := 5*r^2 + extra*(r^2+(u+2))
  have ht : rowCap u r * 2^(r+1) + 1 ≤ 2^(e+(r+1)+1) := by
    rw [pow_succ 2 (e+(r+1)),mul_two,pow_add 2 e (r+1)]
    exact Nat.add_le_add le_rfl (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  have hh : 4*r+1 ≤ 2^(4*r+1) := (Nat.lt_two_pow_self).le
  refine (Nat.mul_le_mul hh (Nat.mul_le_mul_left (2^(14*r^2)*rowCap u r)
    (Nat.mul_le_mul_left (2^r) ht))).trans ?_
  change 2^(4*r+1)*(2^(14*r^2)*2^e*(2^r*2^(e+(r+1)+1))) ≤ _
  simp only [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold e
  have hr : r ≤ r^2 := Nat.le_self_pow (by decide) _
  nlinarith

theorem requestsPerCell_le (u r : ℕ) :
    requestsPerCell u r ≤ 2^((40+2*extra)*(r^2+(u+2))) := by
  let n := (32+2*extra)*(r^2+(u+2))
  have he : 2^(14*r^2)*rowCap u r ≤ 2^n := by
    rw [rowCap,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold n
    nlinarith
  have hh : 2^(14*r^2)*rowCap u r + workLimit u r + 1 ≤ 2^(n+2) := by
    rw [pow_succ 2 (n+1),pow_succ 2 n,mul_two,mul_two]
    exact Nat.add_le_add (Nat.add_le_add he (work_le u r)) ((Nat.pow_pos (show 0 < (2:ℕ) by decide) (n := n)).trans_le (Nat.le_add_right _ _))
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left (show 48 ≤ 2^6 by decide) u) hh).trans ?_
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold n
  nlinarith

end Chart

end Mixed
end GI.LogSquared.Positions
end

