module

public import GITheory.Bound.Cyclic.Separate

@[expose] public section

/-!
# Presenting the power quotients on the same cover

Only the denominator list changes. It is the concatenation of the
powered cyclic lifts and the original denominator generators. The
image in the original quotient of the new denominator is exactly the
desired power subgroup.
-/

namespace GI.Faithful.TopBase

variable {d : ℕ} (J : TopBase d) (j : ℕ)

def relations := (J.cyclicLifts.map fun y => y ^ j) ++ J.cover.relations

theorem relations_length :
    (J.relations j).length = J.cyclicLifts.length + J.cover.relations.length := by
  rw [relations,List.length_append,List.length_map]

theorem relations_exact :
    listGroup (J.relations j) = (Powers.group J.subgroup j).comap J.cover.project := by
  rw [relations,J.cover.lift_list]
  have h : (J.cyclicLifts.map fun y => y ^ j).map J.cover.project =
      (J.cyclicLifts.map J.cover.project).map (fun z => z ^ j) := by
    simp only [List.map_map, Function.comp_def, map_pow]
  rw [h,Powers.generated J.subgroup j _ rfl]

def powerCover : Cover (Fin J.degree) where
  group := J.cover.group
  generators := J.cover.generators
  generated := J.cover.generated
  denominator := (Powers.group J.subgroup j).comap J.cover.project
  normal := inferInstance
  relations := J.relations j
  denominator_generated := J.relations_exact j

theorem large_kernel : J.cover.denominator ≤ (J.powerCover j).project.ker := by
  rw [← J.cover.ker_project,(J.powerCover j).ker_project]
  exact J.cover.project.ker_le_comap _

def transition : J.cover.denote →* (J.powerCover j).denote :=
  J.cover.descend (J.powerCover j).project (J.large_kernel j)

theorem onto : Function.Surjective (J.transition j) := by
  intro g
  obtain ⟨y,rfl⟩ := (J.powerCover j).project_surjective g
  exact ⟨J.cover.project y,rfl⟩

private theorem empty {H : Type} [Group H] : listGroup ([] : List H) = ⊥ := by
  simp [listGroup]

def level : TopBase d where
  degree := J.degree
  cover := J.powerCover j
  classBound := GammaHat.of_surjective _ (J.onto j) J.classBound
  cyclicLifts := []
  normal := by rw [List.map_nil,empty]; infer_instance
  cyclic := by rw [List.map_nil,empty]; infer_instance

theorem level_order :
    Nat.card (J.level j).cover.denote = (Powers.group J.subgroup j).index :=
  (Subgroup.index_comap_of_surjective _ J.cover.project_surjective)

theorem level_one : Nat.card (J.level 1).cover.denote = J.subgroup.index := by
  rw [J.level_order,Powers.one]

theorem level_bound (hj : 0 < j) : Nat.card (J.level j).cover.denote ≤ j * J.subgroup.index := by
  rw [J.level_order]
  exact Powers.index _ j hj

theorem project_all (x y : J.cover.group) :
    (∀ j, 0 < j → j ≤ J.degree + 1 →
      (J.level j).cover.project x = (J.level j).cover.project y) ↔
      J.cover.project x = J.cover.project y := by
  constructor
  · intro h
    apply mul_inv_eq_one.mp
    rw [← map_inv,← map_mul]
    apply Powers.separate J.cover.project J.cover.project_surjective J.subgroup
    intro j hj hn
    exact ((J.level j).cover.project_eq_iff x y).mp (h _ hj hn)
  exact fun h j _ _ => congrArg (J.transition j) h

end GI.Faithful.TopBase
