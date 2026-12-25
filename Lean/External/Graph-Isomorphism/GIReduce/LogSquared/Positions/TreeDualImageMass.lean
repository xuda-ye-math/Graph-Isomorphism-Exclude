module

public import GIReduce.LogSquared.Positions.TreeDualImageTrace

@[expose] public section

/-!
# Price the actual active order while retaining the factor two contraction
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
open FrameTree.Levels
variable {p r W u m : ℕ} [Fact p.Prime] {α Z : Type}
    (l : Level p r W u Z α (levelLimit r W * m))

def scale (R t : ℕ) := 65 * (R * (t+1))

def Level.frameRecord (cost : l.round.index → ℕ) (R t c : ℕ) (i : l.round.index) : Bill :=
  let b := l.record cost c i
  ⟨scale R t * b.mass,b.weight,b.work⟩

theorem Level.price_mass (cost : l.round.index → ℕ) (R t c : ℕ) (i : l.round.index) :
    (∑ a, Nat.clog 2 (Nat.card (childRead l.pieces (l.round.task i) a).range)) *
      (R * (t+1)) ≤ (l.frameRecord cost R t c i).mass := by
  have ho := Finset.sum_le_sum (s := Finset.univ)
    fun a _ => child_order l.pieces (l.round.task i) a
  rw [← Finset.mul_sum,← child_square l.pieces (l.round.task i)] at ho
  refine (Nat.mul_le_mul_right _ ho).trans_eq ?_
  exact Nat.mul_right_comm _ _ _

theorem Level.contract_mass (s : Level p r W (u / 2) Z α (levelLimit r W * m))
    (cost : s.round.index → ℕ) (R t c : ℕ) (i : s.round.index) :
    2 * (s.frameRecord cost R t c i).mass ≤ scale R t * u := by
  change 2 * (scale R t * _) ≤ _
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (s.valid i).2.2.2.1).trans
    (Nat.mul_div_le _ _))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

