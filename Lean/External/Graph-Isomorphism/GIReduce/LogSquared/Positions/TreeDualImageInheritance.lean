module

public import GIReduce.LogSquared.Positions.TreeDualImageChild

@[expose] public section

/-!
# Keep both representations and transfer their bounds to each projected subgroup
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
variable {I O P Z : Type} [Group P] {p r : ℕ} [Fact p.Prime]
    {B : O → PassiveFactor p r} (data : PassiveData P Z B)
    {T : I → Type} [∀ i, Group (T i)] (b : ∀ i, Piece (T i) p r)
    {m : ℕ} {α : Type} (j : Cyclic (ZMod p) (nextGroup b P) m α)

def childLinear (i : I) := projected (childRead b j i) (b i).tag.ψ

theorem child_center (i : I) :
    (childLinear b j i).ker ≤ center (childRead b j i).range :=
  projected_center _ _ (b i).tag.central

theorem child_charge (i : I) :
    r.sqrt * Nat.clog 2 (Nat.card (childLinear b j i).ker) ≤ 1024 * (b i).width := by
  classical
  let _ := (b i).tag.pair.table
  refine (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2
    (projected_size (childRead b j i) (b i).tag.ψ))).trans ?_
  rw [(b i).tag.kernel]
  exact (b i).tag.cost.kernel

theorem child_order (i : I) :
    Nat.clog 2 (Nat.card (childRead b j i).range) ≤ 65 * (b i).weight := by
  classical
  let _ := (b i).tag.pair.table
  exact (Nat.clog_mono_right _ (Subgroup.card_le_card_group _)).trans (b i).tag.cost.order

theorem child_period (i : I) :
    Discrepancy.Periods (childRead b j i).range (2^(33*(b i).width)) := by
  intro y
  obtain ⟨n,hn,hu,he⟩ := (b i).tag.cost.period y.val
  exact ⟨n,hn,hu,Subtype.ext he⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

