module

public import GIReduce.LogSquared.Positions.TreeDualRate

@[expose] public section

/-!
# Bounding the full order on a system of imprimitivity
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

variable {F V : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V]
    {H : Subgroup (V ≃ₗ[F] V)} {u c : ℕ}
variable {t : ℕ} (B : Linear.Blocks H t)

omit [Finite F] in
theorem block_kernel :
    Nat.card B.perm.ker ≤ ∏ i, Nat.card (B.restrict i).range := by
  let f (g : B.perm.ker) (i : Fin t) : (B.restrict i).range :=
    (B.restrict i).rangeRestrict (Subgroup.inclusion (B.ker_le i) g)
  rw [← Nat.card_pi]
  apply Nat.card_le_card_of_injective f
  intro g h he
  apply inv_mul_eq_one.mp
  apply B.separates
  intro i
  rw [map_mul,map_inv,inv_mul_eq_one]
  exact congrArg Subtype.val (congrFun he i)

omit [Finite F] in
include B in
theorem block_count : t ≤ Module.finrank F V := by
  let _ : Module.Finite F V := Module.Finite.of_finite
  rw [B.coordinates.finrank_eq,Module.finrank_pi_fintype]
  calc
    _ = ∑ _ : Fin t, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      have := B.nontrivial i
      exact Module.finrank_pos

omit [Finite F] in
theorem block_order :
    Nat.card H ≤ (∏ i, Nat.card (B.restrict i).range) * t.factorial := by
  rw [← B.perm.ker.card_mul_index,index_ker]
  exact Nat.mul_le_mul (block_kernel B) (B.perm.range.card_le_card_group.trans
    (by rw [Nat.card_perm,Nat.card_fin]))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

