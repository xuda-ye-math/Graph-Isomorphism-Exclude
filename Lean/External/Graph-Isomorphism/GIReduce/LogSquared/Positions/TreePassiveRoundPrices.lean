module

public import GIReduce.LogSquared.Positions.TreePassiveRoundAction

@[expose] public section

/-!
# Two uniform prices for an actual paired position
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.LogSquared.Models Function Subgroup Discrepancy
variable {T : Type} [Group T] {p w : ℕ}
variable (D : Paired T p w)

def pairRate (k : ℕ) := 128*(k+1)

theorem Paired.orderBits {k : ℕ} (h : D.KernelBound k) :
    Nat.clog 2 (Nat.card D.position) ≤ pairRate k * Nat.clog 2 (Nat.card T) := by
  apply Nat.clog_le_of_le_pow
  rw [mul_comm,pow_mul]
  exact (D.orderBound h).trans ((Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _).trans
    (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (by unfold pairRate; omega)))

theorem Paired.matrixBits (k : ℕ) :
    finrank D.model.field D.space * w ≤ pairRate k * Nat.clog 2 (Nat.card T) := by
  rw [D.dim]
  rw [← congrArg (D.model.dimension * ·) D.model.cost,← mul_assoc]
  have h := log_budget (Finite.one_lt_card (α := D.model.field)) D.model.sizes.matrices
  exact h.trans (Nat.mul_le_mul_right _ (by unfold pairRate; omega))

theorem Paired.lower :
    Nat.clog 2 (Nat.card T) ≤ D.model.dimension * w := by
  let _ := D.secondTable
  have hb := Nat.card_le_card_of_injective (fun g : D.model.cover.G =>
    (D.model.cover.matrix g).val) (fun _ _ he => D.model.cover.faithful (Units.ext he))
  rw [Matrix.card_matrix,D.model.cover.dimension] at hb
  apply Nat.clog_le_of_le_pow
  refine (Nat.card_le_card_of_surjective _ D.model.cover.onto).trans (hb.trans ?_)
  rw [← congrArg (D.model.dimension * ·) D.model.cost,← mul_assoc,
    Nat.mul_comm (_ * _),pow_mul 2]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _

end Passive

end Mixed
end GI.LogSquared.Positions
end

