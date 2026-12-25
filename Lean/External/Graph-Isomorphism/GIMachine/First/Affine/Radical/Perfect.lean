module

public import GIMachine.First.Affine.Data

@[expose] public section

/-!
# Testing a section for perfectness

Compute the derived subgroup of the upper node and append the lower
generators. Inclusion of the upper node in the resulting subgroup is
the test used by the radical search.
-/

namespace GI.RAM.First.Affine.RadicalRun

open Formula GI.Tables.Fixed

theorem perfect_iff {d k : ℕ} {x : ImageTask d k} (B U : Node x) :
    listGroup (visible U) ≤ listGroup (visible U.derived ++ visible B) ↔
      Group.IsPerfect (ChiefStep.sectionGroup B.group U.group) := by
  rw [← B.perfect_iff, visible, visible, visible, ← List.map_append, listGroup_map,
    listGroup_map, Subgroup.map_le_map_iff_of_injective x.P.subtype_injective]
  rw [Node.perfect, List.all_eq_true]
  simp only [Tables.Fibers.member_spec x.base _ _]
  exact Subgroup.closure_le _

variable {α : Type} {Γ : Context α} {d k : α → ℕ}
    {x : ∀ i, ImageTask (d i) (k i)} {B U : ∀ i, Node (x i)}

theorem derived (h : Image.Data Γ x) (hu : Image.Given Γ x U) :
    Image.Given Γ x (fun i => (U i).derived) := by
  apply Word.congr (h.ambient.normal (hu.commutators hu h.size) h.size)
  intro i
  simp only [Node.derived]
  rw [Image.normal_map _ (by rw [RightAction.toPerm_ofPerm]; exact (x i).P.subtype_injective)
    _ List.mem_finRange _ (x i).P.subtype_injective (Fintype.card_fin _)]
  simp only [NormalList.commutators, List.map_flatMap, List.flatMap_map, List.map_map,
    Function.comp_def, commutatorElement_def, map_inv, map_mul]

theorem perfect_num (h : Image.Data Γ x) (hb : Image.Given Γ x B) (hu : Image.Given Γ x U) :
    Num Γ (fun i => Image.bit
      (Group.IsPerfect (ChiefStep.sectionGroup (B i).group (U i).group))) := by
  apply (hu.included ((derived h hu).append hb) h.size).congr
  intro i
  exact congrArg Image.bit (propext (perfect_iff (B i) (U i)))

end GI.RAM.First.Affine.RadicalRun
