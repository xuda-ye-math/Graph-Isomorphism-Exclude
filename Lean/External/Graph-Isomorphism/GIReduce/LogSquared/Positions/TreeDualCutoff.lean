module

public import GIReduce.LogSquared.Positions.TreeDualOrder
public import GIReduce.LogSquared.Positions.TreePassiveRoundJointCount
public import GITheory.FPT.Outer

@[expose] public section

/-!
# Small image orders at the inherited width threshold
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

open Module
variable {F V G : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V]
    [Group G] {r : ℕ}

theorem space_bits (F V : Type) [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V] :
    Nat.card V ≤ 2^(finrank F V * Nat.clog 2 (Nat.card F)) := by
  let _ : Module.Finite F V := Module.Finite.of_finite
  rw [natCard_eq_pow_finrank (K := F) (V := V),mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _

theorem cutoff_dimension (r : ℕ) : r ≤ 2^(8*(eighth r)^7) := by
  rw [mul_comm,pow_mul]
  exact (eighth_spec r).trans (Nat.pow_le_pow_left
    ((Nat.le_self_pow (by decide : 7 ≠ 0) _).trans Nat.lt_two_pow_self.le) _)

def smallRate := 23 + 2*CFSG.Scale.outerPower

theorem cutoff (main : CFSG) (σ : G →* (V ≃ₗ[F] V))
    [IsSemisimpleModule (Family.algebra σ) V] (hr : 0 < r) (hs : Small (sectionBits r) G)
    (hw : finrank F V * Nat.clog 2 (Nat.card F) ≤ r) :
    Nat.clog 2 (Nat.card σ.range) ≤ smallRate * (eighth r)^7 *
      (finrank F V * Nat.clog 2 (Nat.card F)) := by
  have hd := (Nat.le_mul_of_pos_right _ (Nat.clog_pos (by decide : 1 < 2)
    (Finite.one_lt_card (α := F)))).trans hw
  have hu : 0 < (eighth r)^7 := by
    have he : 0 < eighth r := Nat.pos_of_ne_zero fun hz => by
      simpa [hz] using (hr.trans_le (eighth_spec r))
    exact pow_pos he _
  have ht : Small (((eighth r)^7)^2) G := by
    rw [← pow_mul]
    exact hs.at_eighth
  have hp := order σ main.factors.outer_order ht (hd.trans (cutoff_dimension r))
  have hc : 8*(eighth r)^7 + primitiveRate CFSG.Scale.outerPower ((eighth r)^7)
      ≤ smallRate * (eighth r)^7 := by
    have h := Nat.le_mul_of_pos_right (13+2*CFSG.Scale.outerPower) hu
    unfold smallRate primitiveRate
    rw [show 23+2*CFSG.Scale.outerPower = 10+(13+2*CFSG.Scale.outerPower) by omega,add_mul]
    omega
  apply Nat.clog_le_of_le_pow
  rw [mul_comm,pow_mul]
  exact hp.trans ((Nat.pow_le_pow_left (space_bits F V) _).trans
    (Nat.pow_le_pow_right (by positivity) hc))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

