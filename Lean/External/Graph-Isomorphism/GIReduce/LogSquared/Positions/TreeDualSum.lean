module

public import GIReduce.LogSquared.Positions.TreeDualSupply

@[expose] public section

/-!
# Total natural width and inherited kernel charges for a varying family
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

open Module Discrepancy
variable {I : Type} [Fintype I] {T : I → Type} [∀ i, Group (T i)]
    {F V : I → Type} [∀ i, Field (F i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (F i) (V i)]
    {p r : ℕ} {n : I → ℕ} (d : ∀ i, Tagged (T i) (F i) (V i) p (n i) r)

def inheritedWidth (F V : Type) [Field F] [AddCommGroup V] [Module F V] :=
  finrank F V * Nat.clog 2 (Nat.card F)

include d in
theorem tagged_totals {B : ℕ} (hb : (∑ i, inheritedWidth (F i) (V i)) ≤ B) :
    (∑ i, n i) ≤ 32*B ∧
    r.sqrt * (∑ i, Nat.clog 2 (Nat.card (d i).ψ.ker)) ≤ 1024*B ∧
    (∑ i, Nat.clog 2 (Nat.card (d i).pair.position)) ≤
      65 * (∑ i, (d i).pair.model.dimension*n i) ∧
    (∑ i, (d i).pair.model.dimension*n i) ≤ 128 * (∑ i, Nat.clog 2 (Nat.card (T i))) := by
  refine ⟨?_,?_,?_,?_⟩
  · refine le_trans ?_ (Nat.mul_le_mul_left 32 hb)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (d i).cost.natural
  · refine le_trans ?_ (Nat.mul_le_mul_left 1024 hb)
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [(d i).kernel]
    exact (d i).cost.kernel
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (d i).cost.order
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (d i).cost.matrix

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

