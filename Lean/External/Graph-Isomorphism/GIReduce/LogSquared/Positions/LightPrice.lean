module

public import GIReduce.LogSquared.Positions.LightWeight

@[expose] public section

/-!
# Uniform overhead paid by large batches or by a lost width
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.Position.Batches.Mixed GI.Tables Module GI.Primitive GI.Position.BudgetTest
namespace LightTree
open Chart

def seedFee (u : ℕ) := (24 + quartic) * (lightCap u)^2
def leafScale := (24 + quartic) * (2^36 * 3)

theorem cap_cube (u : ℕ) (hu : 0 < u) :
    lightCap u ^ 3 ≤ 2^36 * 3 * u := by
  unfold lightCap
  rw [← pow_mul, Nat.mul_assoc (2^36)]
  have hh : Nat.clog 2 (u+2) ≤ height (u+2) :=
    Nat.clog_le_of_le_pow (height_bound _).le
  exact (Nat.pow_le_pow_left hh _).trans ((height_power (show 0 < u+2 by omega) 6).trans
    (Nat.mul_le_mul_left _ (by omega)))

private theorem fee_core (a u : ℕ) (hu : 0 < u) :
    a * lightCap u ^ 2 * lightCap u ≤ a * (2^36 * 3) * u := by
  rw [Nat.mul_assoc a,← pow_succ,Nat.mul_assoc a]
  exact Nat.mul_le_mul_left _ (cap_cube u hu)

theorem seedFee_le (u : ℕ) (hu : 0 < u) :
    seedFee u * lightCap u ≤ leafScale * u :=
  fee_core (24 + quartic) u hu

theorem row_fee {u n : ℕ} (hn : n ≤ u) :
    2*(lightCap u)^2 + 6*lightCap u + charge n (lightCap u) + 1 ≤ seedFee u := by
  have ht : 0 < Nat.clog 2 (u+2) := Nat.clog_pos (by decide) (by omega)
  have hh := height_of_lt ht ((show n < u+2 by omega).trans_le (Nat.le_pow_clog (by decide) _))
  have he : height n ^ 4 ≤ lightCap u ^ 2 := by
    unfold lightCap
    rw [← pow_mul]
    exact Nat.pow_le_pow_left hh 4
  have hb := (charge_le n (lightCap u)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left quartic he) _)
  unfold seedFee
  rw [add_mul]
  have hp := lightCap_pos u
  nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) (lightCap u)]

end LightTree

end Mixed
end GI.LogSquared.Positions
end

