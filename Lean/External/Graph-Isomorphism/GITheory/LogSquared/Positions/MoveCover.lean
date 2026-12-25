module

public import GITheory.Group.Semisimple.Lift
public import GITheory.Group.Cover
public import Mathlib.GroupTheory.Frattini

@[expose] public section

/-!
# Minimal covers have solvable kernel and preserve generating lengths
-/

noncomputable section
namespace GI.LogSquared.Positions
open Function Subgroup

namespace Movement
open RadicalFree
variable {G Q T : Type} [Group G] [Group Q] [Group T] {p : G →* Q} {f : T →* Q}
    (D : Lift p f)

theorem in_frattini : D.proj.ker ≤ frattini D.L := by
  unfold frattini Order.radical
  refine le_iInf fun M => le_iInf fun hm => ?_
  by_contra he
  have hs := hm.2 _ (show M < M ⊔ D.proj.ker from
    lt_of_le_not_ge le_sup_left (fun h => he (le_sup_right.trans h)))
  have h := congrArg (fun K : Subgroup D.L => K.map D.proj) hs
  change (M ⊔ D.proj.ker).map D.proj = (⊤ : Subgroup D.L).map D.proj at h
  rw [Subgroup.map_sup,(Subgroup.map_eq_bot_iff _).mpr (le_refl D.proj.ker),sup_bot_eq,
    map_top_of_surjective _ D.onto] at h
  exact hm.1 (D.minimal M h)

theorem kernel_solvable [Finite G] : Group.IsSolvable D.proj.ker := by
  have := frattini_nilpotent (G := D.L)
  exact Group.isSolvable_of_isSolvable_injective (inclusion_injective (in_frattini D))

theorem lift_length (s : List T) (hs : listGroup s = ⊤) :
    ∃ l : List G, listGroup l = D.L ∧ l.length = s.length := by
  obtain ⟨g,hg⟩ := D.onto.hasRightInverse
  have h : listGroup (s.map g) = ⊤ := by
    apply D.minimal
    rw [← listGroup_map,List.map_map,hg.comp_eq_id,List.map_id,hs]
  refine ⟨(s.map g).map D.L.subtype,?_,by simp⟩
  rw [listGroup_map,h,Subgroup.map_top,subtype_range]

theorem small_cover [Finite G] {π : G →* Q} (hp : Surjective π) :
    ∃ J : Subgroup G, Surjective (π.comp J.subtype) ∧ Group.IsSolvable (π.comp J.subtype).ker := by
  obtain ⟨D⟩ := RadicalFree.exists_lift π hp (MonoidHom.id Q) injective_id
  have he : π.comp D.L.subtype = D.proj := MonoidHom.ext D.agrees
  exact ⟨D.L,he.symm ▸ D.onto,by rw [he]; exact kernel_solvable D⟩

end Movement

end GI.LogSquared.Positions
end


