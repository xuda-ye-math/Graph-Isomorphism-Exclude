module

public import GIReduce.Bound.LogSquared.Central.Representatives
public import GITheory.Table.Fixed.Alternating.Orbit
public import GITheory.Table.Roster

@[expose] public section

/-!
# Computing conjugation rows without a group enumeration

Search for the images of one lifted representative. All tests
are equalities of actual linear transformations.
-/

set_option autoImplicit false
namespace GI.LogSquared.Central
open GI.FiniteAlgebra Subgroup Module
variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
  (ρ : LinearRight F G V)
open GI.Vector.Affine GI.Tables GI.Tables.Fixed GI.Sift
variable [Finite G] [Finite V] (J : Subgroup G) [J.Normal]
    [DecidableEq (V ≃ₗ[F] V)] (s : List G) (m : ℕ)

def moves := (Recognition.conjugate ρ.left.range).comap ρ.left.rangeRestrict

def images (x : J) :=
  let y := ρ.left.rangeRestrict x.val
  (stages (moves ρ) y s (m^2)).map ((moves ρ).act y)

variable (he : IsField (ρ.intertwiners ⊤)) (hs : listGroup s = ⊤)
    (hm : Nat.card (ρ.projected J).range ≤ m)

include he hm in
omit [DecidableEq (V ≃ₗ[F] V)] in
theorem image_bound (x : J) :
    Nat.card (Set.range ((moves ρ).act (ρ.left.rangeRestrict x.val))) ≤ m^2 := by
  have h := (orbit ρ J he x).trans (Nat.pow_le_pow_left hm 2)
  have : Finite ρ.left.range := Finite.of_surjective _ ρ.left.rangeRestrict_surjective
  refine le_trans (Nat.card_le_card_of_injective (Set.inclusion ?_) (Set.inclusion_injective _)) h
  rintro _ ⟨g,rfl⟩
  exact ⟨ρ.left.rangeRestrict g,rfl⟩

include he hm in
theorem images_length (x : J) : (images ρ J s m x).length ≤ m^2 := by
  have : Finite ρ.left.range := Finite.of_surjective _ ρ.left.rangeRestrict_surjective
  have hb := image_bound ρ J m he hm x
  rw [images,List.length_map,← reached_card]
  exact (reached_bound _ _ _ (Subtype.val : Set.range ((moves ρ).act (ρ.left.rangeRestrict x.val)) → _)
    (fun g _ => ⟨⟨_,g,rfl⟩,rfl⟩) _).trans hb

include he hs hm in
theorem images_iff (x : J) (y : ρ.left.range) :
    y ∈ images ρ J s m x ↔ ∃ g, (moves ρ).act (ρ.left.rangeRestrict x.val) g = y := by
  rw [images,List.mem_map]
  refine ⟨fun ⟨g,_,hg⟩ => ⟨g,hg⟩,?_⟩
  rintro ⟨g,rfl⟩
  have : Finite ρ.left.range := Finite.of_surjective _ ρ.left.rangeRestrict_surjective
  exact (mem_reached _ _ _).mp (reached_complete _ _ _
    (Subtype.val : Set.range ((moves ρ).act (ρ.left.rangeRestrict x.val)) → _)
    (fun t _ => ⟨⟨_,t,rfl⟩,rfl⟩) _ (image_bound ρ J m he hm x)
      (hs.ge (mem_top g)))

end GI.LogSquared.Central
