module

public import GIReduce.LogSquared.Positions.TreeDualPassiveOmit

@[expose] public section

/-!
# Each ambient factor supplies a faithful right action for the passive solver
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
open Function
variable {p r : ℕ} {I : Type} (B : I → PassiveFactor p r)

open GI.FiniteAlgebra Module

def localFactors : Local (fun i => (B i).G) where
  E i := (B i).F
  V i := (B i).V
  dim _ := Module.Finite.of_finite
  act i := Movement.right (B i).ρ
  central i x h := by
    have hx : (B i).ρ x⁻¹ = 1 := LinearEquiv.ext h
    have he := inv_eq_one.mp ((B i).faithful (hx.trans (map_one _).symm))
    rw [he]
    exact one_mem _

theorem local_faithful (i : I) : Injective (Test.matrix ((localFactors B).act i)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  rw [Test.matrix_ker]
  exact Movement.right_kernel (B i).ρ (B i).faithful

theorem eighth_mono {s : ℕ} (h : r ≤ s) : eighth r ≤ eighth s :=
  Nat.find_min' (eighth_exists r) (h.trans (eighth_spec s))

theorem passive_at {s : ℕ} (h : r ≤ s) (i : I) :
    Small ((eighth s)^14) (B i).G := by
  intro T _ _ _ ht
  exact ((B i).small.at_eighth T ht).trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (eighth_mono h) _))

theorem order_at {s : ℕ} (h : r ≤ s) (i : I) :
    Nat.clog 2 (Nat.card (B i).G) ≤ smallRate * (eighth s)^7 * (localFactors B).bits i :=
  (B i).order.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (eighth_mono h) _)))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

