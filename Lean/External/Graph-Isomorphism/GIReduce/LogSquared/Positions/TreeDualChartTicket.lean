module

public import GIReduce.LogSquared.Positions.TreeDualChartTotal

@[expose] public section

/-!
# Fit the accumulated stack trace into the scalar caller allowance
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.Service GI.Position.WreathAction
open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart

open Passive Passive.DualAxis
variable [DecidableEq X] {r : ℕ} (h : LinearLayout A w u r p)

def scalarPower (j : ℕ) := (2*j+2)*184+1

private theorem stack_size {m n e b j : ℕ} (he : e ≤ n) (hb : b ≤ m^j) :
    e*b^2+2 ≤ (m+n+2)^(2*j+2) := by
  let y := m+n+2
  have ht : 2 ≤ y := by unfold y; omega
  have hd : b ≤ y^j := hb.trans (Nat.pow_le_pow_left (by unfold y; omega) _)
  have hp := Nat.mul_le_mul (he.trans (show n ≤ y by unfold y; omega)) (Nat.pow_le_pow_left hd 2)
  rw [← pow_mul,Nat.mul_comm j 2,← pow_succ'] at hp
  have hy := ht.trans (Nat.le_self_pow (Nat.succ_ne_zero (2*j)) y)
  exact (Nat.add_le_add hp hy).trans
    ((two_mul _).symm.le.trans ((Nat.mul_le_mul_right _ ht).trans_eq (pow_succ' _ _).symm))

theorem scalar_ticket {A B m n e b j K a : ℕ}
    (hc : a ≤ 2^(A*B) * (e*b^2+2)^184)
    (he : e ≤ n) (hb : b ≤ m^j) (hw : B ≤ 259*K) :
    a+1 ≤ 2^((A*259)*K) * (m+n+2)^scalarPower j := by
  have h := Nat.pow_le_pow_left (stack_size he hb) 184
  rw [← pow_mul] at h
  have ha := hc.trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left A hw)) h)
  rw [← Nat.mul_assoc A] at ha
  have hu : 0 < 2^((A*259)*K) * (m+n+2)^((2*j+2)*184) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
  rw [scalarPower,pow_succ,← Nat.mul_assoc]
  refine (Nat.add_le_add ha hu).trans ?_
  rw [← mul_two]
  exact Nat.mul_le_mul_left _ (by omega)

end Chart

end Mixed
end GI.LogSquared.Positions
end

