module

public import GIReduce.LogSquared.Positions.TreeDualImageInheritance

@[expose] public section

/-!
# Per-child level invariant on the actual group, including the full passive list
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
variable [Fintype I] [Fintype O] {W u : ℕ}

def Inherited (W u : ℕ) (B : O → PassiveFactor p r) : Prop :=
    Labels (childNamed b j) (childPass b j).rangeRestrict (actual (childRead b j)) ∧
    Small (sectionBits r) (childPass b j).range ∧
    (∑ o, passiveWidth (B o)) + (∑ i, (b i).width) ≤ W ∧
    (childNamed b j).squareCost ≤ u ∧
    r.sqrt * (∑ i, Nat.clog 2 (Nat.card (childLinear b j i).ker)) ≤ 1024 * W ∧
    (∑ i, Nat.clog 2 (Nat.card (childRead b j i).range)) ≤ 65 * u ∧
    ∀ i, (b i).width ≤ r ∧ (b i).n ≤ 32 * (b i).width ∧
      (childLinear b j i).ker ≤ center (childRead b j i).range ∧
      Discrepancy.Periods (childRead b j i).range (2^(33*(b i).width))

include data in
theorem child_inherited
    (hw : (∑ o, passiveWidth (B o)) + (∑ i, (b i).width) ≤ W)
    (hu : (∑ i, (b i).weight) ≤ u) : Inherited b j W u B := by
  refine ⟨child_actual b j,data_small (childData data b j),hw,
    (child_square b j).le.trans hu,?_,?_,fun i =>
      ⟨(b i).width_le,(b i).natural,child_center b j i,child_period b j i⟩⟩
  · refine le_trans ?_ (Nat.mul_le_mul_left 1024 ((Nat.le_add_left _ _).trans hw))
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => child_charge b j i
  · refine le_trans ?_ (Nat.mul_le_mul_left 65 hu)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => child_order b j i

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

