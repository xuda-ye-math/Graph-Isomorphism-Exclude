module

public import GIReduce.LogSquared.Tables.Parent
public import GITheory.Table.Block.Sections

@[expose] public section

/-!
# The two bounds on a star in the coset tree

Inside a right coset Ux each child Sy contributes the distinct
right coset of y times the inverse of x in U. The action on children
factors through a subgroup of the listed image.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Tables

variable {T G : Type} [Group T] [Group G]

namespace Node

variable (D : Listing T) (S U : Node T) (ν : G →* T)

variable (h : S.group ≤ U.group)

theorem width [Finite T] (a : Fin (U.points D).length) :
    ((S.above D U ν h).children a).points.length ≤ S.group.relIndex U.group := by
  let p := S.above D U ν h
  obtain ⟨x,rfl⟩ := U.onto D a
  let A := p.children (U.point D x)
  choose y hy using fun i : A.Index => S.onto D (A.atRow i)
  have hk (i : A.Index) : y i * x⁻¹ ∈ U.group := by
    rw [← U.point_eq D,← S.above_point D U ν h,hy]
    exact p.parent_at _ i
  let k (i : A.Index) : U.group := ⟨_,hk i⟩
  let f (i : A.Index) : U.group ⧸ S.group.subgroupOf U.group := QuotientGroup.mk (k i)⁻¹
  have hi : Function.Injective f := by
    intro i j e
    have he : ((k i)⁻¹)⁻¹ * (k j)⁻¹ ∈ S.group.subgroupOf U.group :=
      QuotientGroup.eq.mp e
    rw [inv_inv] at he
    change y i * x⁻¹ * (y j * x⁻¹)⁻¹ ∈ S.group at he
    rw [mul_inv_rev,inv_inv,← mul_assoc,inv_mul_cancel_right] at he
    apply A.injective
    rw [← hy,← hy]
    exact (S.point_eq D _ _).mpr he
  have hc := Nat.card_le_card_of_injective f hi
  change Nat.card (Fin A.points.length) ≤ _ at hc
  rw [Nat.card_fin] at hc
  exact hc

theorem limits [Finite T] {B V : ℕ} (hb : S.group.relIndex U.group ≤ B)
    (hv : Nat.card T ≤ V) : Limits B V (S.above D U ν h) := by
  refine ⟨fun a => (S.width D U ν h a).trans hb,?_⟩
  intro a
  let p := S.above D U ν h
  let π := (p.children a).action.toPerm
  have hs : IsSection T π.range := by
    apply IsSection.of_ker_le (ν.comp ((U.action D ν).stabilizer a).subtype)
      _ π.rangeRestrict_surjective
    rw [π.ker_rangeRestrict]
    exact Vector.Homogeneous.Terminal.Row.child_fixed p a (S.fixes D ν)
  exact hs.card_le.trans hv

end Node
end GI.LogSquared.Star
