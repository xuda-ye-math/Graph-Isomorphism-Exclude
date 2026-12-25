module

public import GIReduce.LogSquared.Tables.Image

@[expose] public section

/-!
# Composing the index bounds without increasing the exponent

The row stabilizer lies in M. The group on which we continue need
only map into M. It need not contain the stabilizer and its map need
not be injective. No transitivity hypothesis is used in this step.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Tables

variable {T G : Type} [Group T] [Group G]
variable {B a m : ℕ} (φ : G →* T) (H M : Subgroup T) (hh : H ≤ M)
    (hm : φ.range ≤ M) (he : φ.range.index ≤ M.index^a)

include hh hm in
theorem remaining_index [Finite T] :
    (H.comap φ).index * M.index ≤ H.index := by
  have h : H.relIndex M ≠ 0 := (show 0 < (H.subgroupOf M).index from Subgroup.index_pos).ne'
  rw [Subgroup.index_comap,← Subgroup.relIndex_mul_index hh]
  exact Nat.mul_le_mul_right _ (Subgroup.relIndex_le_of_le_right hm h)

include hh hm he in
theorem splice_index [Finite T] [Finite G] (K : Subgroup G)
    (hk : K.index ≤ (H.comap φ).index^a) : (K.map φ).index ≤ H.index^a := by
  have h₁ : (K ⊔ φ.ker).index ≤ K.index :=
    Nat.le_of_dvd Subgroup.index_pos (Subgroup.index_dvd_of_le le_sup_left)
  rw [Subgroup.index_map]
  refine (Nat.mul_le_mul (h₁.trans hk) he).trans ?_
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (remaining_index φ H M hh hm) _

variable [DecidableEq T] (D : Listing T) (A : Listing G)
    (τ : RightAction T (Fin m)) (i : Fin m) (hi : τ.stabilizer i ≤ M)
    {U : Node T} (start : Chain B U) (hu : U.group = φ.range)

def splice (C : Refinement (τ.comap φ) i B (((τ.comap φ).stabilizer i).index^a)) :
    Refinement τ i B ((τ.stabilizer i).index^a) where
  last := C.last.image A φ
  chain := append D A φ start hu C.chain
  stops := Subgroup.map_le_iff_le_comap.mpr C.stops
  leaves := by
    have := A.finite
    have := D.finite
    exact splice_index φ _ M hi hm he C.last.group C.leaves

end GI.LogSquared.Star
