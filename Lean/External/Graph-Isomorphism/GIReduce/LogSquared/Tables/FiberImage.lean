module

public import GIReduce.LogSquared.Tables.Pure

@[expose] public section

/-!
# Computing the image of the pure subgroup on a fiber

The local group is a subgroup of the actual permutation image of
the tag stabilizer. Membership uses the projected generator list
and bounded-list sifting.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L X Y : Type} [Group G] [Group L] {n : ℕ}
    {ρ : RightAction G (Fin n)}

namespace Flags
variable {k j : ℕ} {τ : RightAction G (Fin k)}

def imageNode {H Y : Type} [Group H] [Group Y] [DecidableEq Y]
    (β : RightAction Y (Fin n)) (hb : Function.Injective β.toPerm)
    (u : H →* Y) (l : List H) (hl : listGroup l = ⊤) : Node Y where
  group := u.range
  test y := decidable_of_iff (Sift.fastMember β (List.finRange n) (l.map u) y = true) (by
    rw [Sift.fastMember_correct β hb _ List.mem_finRange,listGroup_map,hl,Subgroup.map_top])

namespace Parts
variable (F : Parts τ) (ρ : RightAction G (Fin n))
    (a : (F.tags ρ j).Index)

abbrev localAction := (F.children ρ a).action

def project : F.pure ρ a →* (F.localAction ρ a).toPerm.range :=
  (F.localAction ρ a).toPerm.rangeRestrict.comp (Subgroup.inclusion (F.pure_inside ρ a))

def designated : Node (F.localAction ρ a).toPerm.range :=
  imageNode (RightAction.ofPerm (F.localAction ρ a).toPerm.range.subtype)
    (by rw [RightAction.toPerm_ofPerm]; exact Subgroup.subtype_injective _)
    (F.project ρ a) _ (Service.fullList_eq (F.pure ρ a) (F.gens (slot (F.mark ρ a))) rfl)

theorem designated_transitive :
    (onRows (F.localAction ρ a) (F.designated ρ a)).Transitive := by
  intro i b
  obtain ⟨g,hg,he⟩ := F.child_transitive ρ a i b
  refine ⟨(F.project ρ a).rangeRestrict ⟨g.val,hg⟩,?_⟩
  change ((F.localAction ρ a).toPerm g)⁻¹ i = b
  rw [RightAction.inv_toPerm_apply]
  exact he

theorem designated_normal : (F.designated ρ a).group.Normal := by
  constructor
  intro y hy z
  obtain ⟨x,rfl⟩ := (show y ∈ (F.project ρ a).range from hy)
  obtain ⟨g,rfl⟩ := (F.localAction ρ a).toPerm.rangeRestrict_surjective z
  let w : F.pure ρ a := ⟨g.val * x.val * g.val⁻¹,F.pure_normal ρ a g.property x.property⟩
  refine ⟨w,?_⟩
  let u := Subgroup.inclusion (F.pure_inside ρ a)
  have he : u w = g * u x * g⁻¹ := Subtype.ext rfl
  change (F.localAction ρ a).toPerm.rangeRestrict (u w) = _
  rw [he,map_mul,map_mul,map_inv]
  rfl

end Parts
end Flags
end GI.LogSquared.Star
