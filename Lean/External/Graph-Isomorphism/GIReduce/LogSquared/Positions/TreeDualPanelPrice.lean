module

public import GIReduce.LogSquared.Positions.TreeDualImageLast

@[expose] public section

/-!
# A single radius and quadratic order cap for all the active positions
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
open Module GI.LogSquared.Models
variable {p r : ℕ} {T : Type} [Group T] (a : Piece T p r)

theorem Piece.positive : 0 < a.width := by
  have h := a.tag.pair.width_pos.trans_le a.natural
  exact Nat.pos_of_mul_pos_left h

theorem Piece.active_bound : a.n ≤ 32*r :=
  a.natural.trans (Nat.mul_le_mul_left _ a.width_le)

theorem Piece.order_bound :
    Nat.clog 2 (Nat.card a.tag.pair.position) ≤ 65 * (32*r)^2 := by
  have h : a.tag.pair.model.dimension ≤ a.n :=
    (Nat.le_mul_of_pos_right _ (Nat.clog_pos (by decide : 1 < 2)
      (Finite.one_lt_card (α := a.tag.pair.model.field)))).trans_eq a.tag.pair.model.cost
  rw [pow_two]
  exact a.tag.cost.order.trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (h.trans a.active_bound) a.active_bound))

variable {I : Type} [Fintype I] {G : I → Type} [∀ i, Group (G i)]
    (b : ∀ i, Piece (G i) p r)

theorem active_count : Fintype.card I ≤ ∑ i, (b i).width := by
  simpa using (Finset.sum_le_sum (s := Finset.univ) (f := fun _ => 1)
    (g := fun i => (b i).width) (fun i _ => (b i).positive))

theorem panel_count {s W : ℕ} (hr : 0 < r) (hs : s ≤ 2^r) (hW : W ≤ s*r)
    (hw : (∑ i, (b i).width) ≤ W) : Fintype.card I + 1 ≤ 2^(32*r) := by
  refine (Nat.add_le_add ((active_count b).trans hw) (by decide : 1 ≤ 2)).trans ?_
  apply (Nat.le_pow_clog (by decide : 1 < 2) _).trans
  exact Nat.pow_le_pow_right (by decide) ((le_max_right _ _).trans
    ((terminal_linear hr hs hW).trans (Nat.mul_le_mul_right _ (by decide))))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

