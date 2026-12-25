module

public import GIReduce.LogSquared.Positions.TreePassiveRoundIndex

@[expose] public section

/-!
# The discarded direct factors give the exact relative index
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree
variable {G Q : Type} [Group G] [Group Q] (q : G →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]
    (omitSet : Finset (Index P))
open Subgroup

abbrev omitted := selectedAxes q P (fun i : omitSet => i.val)

def retained : Subgroup G := (omitted q P omitSet).ker.map (layer q P).subtype

theorem retained_le : retained q P omitSet ≤ layer q P := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

theorem retained_iff {x : G} (hx : x ∈ layer q P) :
    x ∈ retained q P omitSet ↔ omitted q P omitSet ⟨x,hx⟩ = 1 := by
  change (⟨x,hx⟩ : layer q P) ∈ ((omitted q P omitSet).ker.map
    (layer q P).subtype).comap (layer q P).subtype ↔ _
  rw [comap_map_eq_self_of_injective (layer q P).subtype_injective]
  rfl

include hq in
theorem retained_index :
    (retained q P omitSet).index =
      (∏ i : omitSet, Nat.card (simpleType P i.val)) * (layer q P).index := by
  rw [← relIndex_mul_index (retained_le q P omitSet)]
  change (((omitted q P omitSet).ker.map (layer q P).subtype).comap
    (layer q P).subtype).index * _ = _
  have hu : Surjective (omitted q P omitSet) :=
    selectedAxes_onto q hq P _ Subtype.val_injective
  rw [comap_map_eq_self_of_injective (layer q P).subtype_injective,index_ker,
    MonoidHom.range_eq_top.mpr hu,Nat.card_congr (topEquiv.toEquiv),Nat.card_pi]

def loss := ∑ i : omitSet, Nat.clog 2 (Nat.card (simpleType P i.val))

include hq in
theorem retained_cap :
    (retained q P omitSet).index ≤ 2^(loss P omitSet + Nat.clog 2 (layer q P).index) := by
  rw [retained_index q hq,pow_add,loss,← Finset.prod_pow_eq_pow_sum]
  exact Nat.mul_le_mul (Finset.prod_le_prod fun _ _ => Nat.le_pow_clog (by decide) _)
    (Nat.le_pow_clog (by decide) _)

end Passive

end Mixed
end GI.LogSquared.Positions
end

