module

public import GIReduce.LogSquared.Positions.TreeDualBlocks

@[expose] public section

/-!
# Pay once for the block permutation at each internal node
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

theorem factorial {t r : ℕ} (h : t ≤ r) : r * t.factorial ≤ r^t ∨ t = 0 := by
  induction t with
  | zero => exact Or.inr rfl
  | succ t ih =>
    left
    cases t with
    | zero => simp
    | succ t =>
      have he := (ih (by omega)).resolve_right (by omega)
      rw [Nat.factorial_succ,mul_left_comm,pow_succ']
      exact Nat.mul_le_mul h he

variable {F V : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V]
    {H : Subgroup (V ≃ₗ[F] V)} {u c : ℕ}
variable {t : ℕ} (B : Linear.Blocks H t)

omit [Finite F] in
theorem product_bound {z : ℕ} (ht : 2 ≤ t) (hl : t ≤ z)
    (h : ∀ i, z * Nat.card (B.restrict i).range ≤ Nat.card (B.space i)^c) :
    z * Nat.card H ≤ Nat.card V^c := by
  calc
    _ ≤ z * ((∏ i, Nat.card (B.restrict i).range) * t.factorial) :=
      Nat.mul_le_mul_left _ (block_order B)
    _ ≤ z^t * ∏ i, Nat.card (B.restrict i).range := by
      rw [mul_comm (∏ i, _),← mul_assoc]
      exact Nat.mul_le_mul_right _ ((factorial hl).resolve_right (by omega))
    _ = ∏ i, z * Nat.card (B.restrict i).range := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    _ ≤ ∏ i, Nat.card (B.space i)^c := Finset.prod_le_prod (fun i _ => h i)
    _ = _ := by rw [Finset.prod_pow,← B.card]

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

