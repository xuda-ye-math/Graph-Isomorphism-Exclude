module

public import GITheory.Group.Height.Outer.Order.Basic
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-!
# Counting images by representatives

An image can be counted in stages by passing to a subgroup of known
index. Within that subgroup it suffices to assign data that determine
the image. No uniqueness of the data is required.
-/

namespace GI.Simple.OuterOrder

variable {G H X : Type*} [Group G] [Group H]

theorem card_range [Finite X] (p : G →* H) (R : G → X → Prop)
    (cover : ∀ a, ∃ x, R a x)
    (same : ∀ a b x, R a x → R b x → p a = p b) :
    Nat.card p.range ≤ Nat.card X := by
  choose f hf using cover
  choose s hs using p.rangeRestrict_surjective
  apply Nat.card_le_card_of_injective (fun x => f (s x))
  intro x y he
  have h : p (s x) = p (s y) := same _ _ _ (hf _) ((show f (s x) = f (s y) from he).symm ▸ hf _)
  exact (hs x).symm.trans ((Subtype.ext h).trans (hs y))

theorem card_stage [Finite G] (p : G →* H) (U : Subgroup G) :
    Nat.card p.range ≤ U.index * Nat.card (p.comp U.subtype).range := by
  let K := U.map p.rangeRestrict
  have hi : K.index ≤ U.index :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero U.index_ne_zero_of_finite)
      (U.index_map_dvd p.rangeRestrict_surjective)
  have he : K.map p.range.subtype = (p.comp U.subtype).range := by
    rw [MonoidHom.range_comp,Subgroup.range_subtype,Subgroup.map_map]
    rfl
  rw [← he,Subgroup.card_map_of_injective p.range.subtype_injective,← K.index_mul_card]
  exact Nat.mul_le_mul_right _ hi

theorem card_onto [Finite G] (p : G →* H) (hp : Function.Surjective p) (U : Subgroup G) :
    Nat.card H ≤ U.index * Nat.card (p.comp U.subtype).range := by
  have h := card_stage p U
  rwa [MonoidHom.range_eq_top_of_surjective p hp,Subgroup.card_top] at h

theorem index_labels [Finite X] (U : Subgroup G) (f : G → X)
    (same : ∀ a b, f a = f b → a⁻¹ * b ∈ U) : U.index ≤ Nat.card X := by
  rw [U.index_eq_card]
  apply Nat.card_le_card_of_injective (fun a : G ⧸ U => f a.out)
  intro a b he
  exact (Quotient.out_eq a).symm.trans
    ((QuotientGroup.eq.mpr (same _ _ he)).trans (Quotient.out_eq b))

theorem field_generator (F : Type*) [Field F] [Finite F] :
    ∃ x : F, Function.Injective (fun σ : RingAut F => σ x) := by
  obtain ⟨z,hz⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  refine ⟨z,?_⟩
  intro σ τ he
  apply RingEquiv.ext
  intro x
  by_cases hx : x = 0
  · rw [hx,map_zero,map_zero]
  obtain ⟨n,hn⟩ := (Submonoid.mem_powers_iff _ _).mp (hz (Units.mk0 x hx))
  have h : (z : F)^n = x := by rw [← Units.val_pow_eq_pow_val,hn]; rfl
  rw [← h,map_pow,map_pow,show σ z = τ z from he]

end GI.Simple.OuterOrder
