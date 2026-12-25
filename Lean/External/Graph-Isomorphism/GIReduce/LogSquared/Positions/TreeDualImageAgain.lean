module

public import GIReduce.LogSquared.Positions.TreeDualImageReturn

@[expose] public section

/-!
# Re-enter from any actual restriction at its local surviving width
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
open GI.LogSquared.Models Function Module
variable {p r u m t : ℕ} [Fact p.Prime] {α I P O Z : Type} [Group P]
    {T : I → Type} [∀ i, Group (T i)] {B : O → PassiveFactor p r}
    (data : PassiveData P Z B) (b : ∀ i, Piece (T i) p r)
    (j : Cyclic (ZMod p) (nextGroup b P) m α)
    [Fintype I] [Fintype O] [Fintype Z]

def currentWidth (B : O → PassiveFactor p r) :=
  (∑ o, passiveWidth (B o)) + (∑ i, (b i).width)

omit [Fintype Z] in
theorem local_charge (B : O → PassiveFactor p r) :
    r.sqrt * (∑ i, Nat.clog 2 (Nat.card (childLinear b j i).ker)) ≤
      1024 * currentWidth b B := by
  refine le_trans ?_ (Nat.mul_le_mul_left 1024 (Nat.le_add_left _ _))
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => child_charge b j i

variable (main : CFSG) (c : CoverFacts) (hr : highThreshold ≤ r)
    (ht : 64 * Named.orderRate ≤ t)
    (h : Gap (childNamed b j) (childPass b j).rangeRestrict.ker t)
    (hu : (childNamed b j).squareCost ≤ u)

include main c hr ht h hu data in
theorem enter_again :
    Nonempty (Level p r (currentWidth b B) (u / 2) Z α (levelLimit r (currentWidth b B) * m)) := by
  classical
  let _ : ∀ o, Fintype (B o).G := fun _ => Fintype.ofFinite _
  let _ : ∀ i, Fintype (b i).tag.pair.position := fun i => (b i).tag.pair.table
  let ambient := pairDomain data (fun i => ↥(b i).tag.pair.position)
  let D := Cut.faithfulDomain j.incl j.injective ambient
  let _ := Finite.of_injective _ D.faithful
  let _ : ∀ i, Finite ((childNamed b j).E i) := fun i =>
    inferInstanceAs (Finite (b i).tag.pair.model.field)
  obtain ⟨l⟩ := actual_level (actual (childRead b j)) (childLinear b j)
    (childPass b j).rangeRestrict (childNamed b j) main c hr (fun i => (b i).width_le)
    (child_center b j) j.task j.x j.y D (childData data b j)
    (le_refl (currentWidth b B)) (local_charge b j B) ht (child_actual b j).detect h
  rw [← j.size]
  exact ⟨l.returnAs (fun x => j.restore x.result) (Nat.div_le_div_right hu)⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

