module

public import GIReduce.LogSquared.Positions.TreeDualColumns
public import GIReduce.LogSquared.Positions.TreeDualThreshold

@[expose] public section

/-!
# Homomorphism count from a large simple summand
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
variable {R W V : Type} [Ring R] [AddCommGroup W] [Module R W] [IsSimpleModule R W]
    [AddCommGroup V] [Module R V] [IsSemisimpleModule R V] [Finite V] [Finite W] {r : ℕ}

theorem hom_bound (hw : Nat.card V ≤ 2^r) (hb : sectionBits r < r * finrank (End R W) W) :
    Nat.card (W →ₗ[R] V)^r.sqrt ≤ Nat.card W := by
  classical
  let D := End R W
  let _ : Finite D := Finite.of_injective (fun f : D => (f : W → W))
    (fun _ _ h => LinearMap.ext (congrFun h))
  let _ : Module.Finite D W := Module.Finite.of_finite
  let t := finrank D W
  have hr : r ≠ 0 := fun he => by simp [he] at hb
  have hl : 2^t ≤ Nat.card W := by
    rw [natCard_eq_pow_finrank (K := D) (V := W)]
    exact Nat.pow_le_pow_left Finite.one_lt_card _
  apply (Nat.pow_le_pow_iff_left hr).mp
  rw [← pow_mul]
  have hf : Finite (W →ₗ[R] V) := Finite.of_injective (fun f : W →ₗ[R] V => (f : W → V))
    (fun _ _ h => LinearMap.ext (congrFun h))
  refine (Nat.pow_le_pow_right Nat.card_pos (column_square hb)).trans ?_
  rw [pow_mul]
  refine (Nat.pow_le_pow_left ((column_bound (R := R) (W := W) (V := V)).trans hw) t).trans ?_
  rw [← pow_mul,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left hl _

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

