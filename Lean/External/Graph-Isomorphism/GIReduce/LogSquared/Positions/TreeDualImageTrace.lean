module

public import GIReduce.LogSquared.Positions.TreeDualImageValid
public import GIReduce.LogSquared.Positions.TreeTransfer

@[expose] public section

/-!
# Count repeated calls in a level, with the inherited width of each entry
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
variable {p r W u m : ℕ} [Fact p.Prime] {Z α : Type}
    (l : Level p r W u Z α (levelLimit r W * m))

def Level.width :=
  (∑ i, passiveWidth (l.B i)) + (∑ i, (l.pieces i).width)

def Level.record (cost : l.round.index → ℕ) (c : ℕ) (i : l.round.index) : Bill where
  mass := (childNamed l.pieces (l.round.task i)).squareCost
  weight := l.round.dim i ^ 2 * 2^(c * l.width)
  work := cost i

theorem Level.contract (s : Level p r W (u / 2) Z α (levelLimit r W * m))
    (cost : s.round.index → ℕ) (c : ℕ) (i : s.round.index) :
    2 * (s.record cost c i).mass ≤ u := by
  exact (Nat.mul_le_mul_left 2 (s.valid i).2.2.2.1).trans (Nat.mul_div_le _ _)

theorem Level.transfer_weight (cost : l.round.index → ℕ) (c : ℕ)
    (reply : ∀ i, l.round.answer i) :
    (((l.round.program.requests reply).map (l.record cost c)).map Bill.weight).sum ≤
      2^(2 * (((4*changeRate+3072)*W) / r.sqrt)) * (m^2 * 2^(c*W)) := by
  refine transfer _ _ l.round.dim _ _ _ (l.round.bound reply) ?_
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left c (l.valid i).2.2.1))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

