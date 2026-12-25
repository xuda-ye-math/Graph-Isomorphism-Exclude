module

public import GIReduce.LogSquared.Positions.TreePassiveRoundCutoff

@[expose] public section

/-!
# The order cutoff implies both the width and minimum degree tests
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.LogSquared.Models GI.Simple GI.RadicalFree Function
variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] [DecidableEq T]
    {u : List T} (main : GI.CFSG) {b r : ℕ}

omit [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] [DecidableEq T] in
theorem model_square {p w : ℕ} (D : NaturalCover T p w) :
    Nat.clog 2 (Nat.card T) ≤ w^2 := by
  let _ := Fintype.ofList D.cover.elements.rows D.cover.elements.all
  have hb := Nat.card_le_card_of_injective (fun g : D.cover.G =>
    (D.cover.matrix g).val) (fun _ _ he => D.cover.faithful (Units.ext he))
  rw [Matrix.card_matrix,D.cover.dimension] at hb
  have hd : D.dimension ≤ w := (Nat.le_mul_of_pos_right _
    (Nat.clog_pos (by decide) (Finite.one_lt_card (α := D.field)))).trans_eq D.cost
  rw [pow_two]
  refine le_trans ?_ (Nat.mul_le_mul_right w hd)
  apply Nat.clog_le_of_le_pow
  refine (Nat.card_le_card_of_surjective _ D.cover.onto).trans (hb.trans ?_)
  rw [← congrArg (D.dimension * ·) D.cost,← mul_assoc,
    Nat.mul_comm (_ * _),pow_mul 2]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _

omit [Group.IsPerfect T] [DecidableEq T] in
theorem wide_degree {p w : ℕ} (D : NaturalCover T p w) (hb : 512 ≤ b)
    (h : (b * Nat.clog 2 (r+2))^2 < Nat.clog 2 (Nat.card T)) :
    b * Nat.clog 2 (r+2) < w ∧ (r+2)^16 < minIndex T := by
  have hw : b * Nat.clog 2 (r+2) < w := by
    by_contra! hn
    exact h.not_ge ((model_square D).trans (Nat.pow_le_pow_left hn _))
  refine ⟨hw,?_⟩
  by_contra! hn
  have hh := log_budget (Finite.one_lt_card (α := D.field))
    (D.sizes.vectors (embeds_minIndex T))
  rw [D.cost] at hh
  have hi : Nat.clog 2 (minIndex T) ≤ 16 * Nat.clog 2 (r+2) := by
    apply Nat.clog_le_of_le_pow
    rw [mul_comm,pow_mul]
    exact hn.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  exact hw.not_ge ((hh.trans (Nat.mul_le_mul_left _ hi)).trans
    (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hb))

end Passive

end Mixed
end GI.LogSquared.Positions
end

