module

public import GITheory.Table.Label.Size

@[expose] public section

/-!
# Grouping by a larger subgroup

One pass keeps one existing index for every right coset of the coarser
subgroup encountered in the list. Membership in a subgroup suffices
both to choose these indices and to extract the corresponding fibers.
No quotient representatives are taken by choice.
-/

namespace GI.Tables.Label

variable {H I : Type*} [Group H] {M K : Subgroup H}
    (L : Side H I) (N : Subgroup H) [DecidablePred (· ∈ N)]

abbrev sameTest (x y : H) : Decidable (Same N x y) :=
  inferInstanceAs (Decidable (x * y⁻¹ ∈ N))

namespace Side

def test (i j : I) :=
  letI := sameTest N (L.label i) (L.label j)
  decide (Same N (L.label i) (L.label j))

theorem test_iff (i j : I) : L.test N i j ↔ Same N (L.label i) (L.label j) :=
  @decide_eq_true_iff _ (sameTest N (L.label i) (L.label j))

def choose : List I → List I
  | [] => []
  | i :: l =>
    let r := choose l
    if r.any (L.test N i) then r else i :: r

def groups : Side H I := ⟨L.choose N L.rows, L.label⟩
def fiber (i : I) : Side H I := ⟨L.rows.filter (L.test N i), L.label⟩

theorem choose_sub (l : List I) : List.Sublist (L.choose N l) l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons i l ih =>
    simp only [choose]
    split
    · exact List.Sublist.cons _ ih
    · exact List.Sublist.cons_cons _ ih

theorem groups_sub : List.Sublist (L.groups N).rows L.rows := L.choose_sub N _

theorem fiber_iff (i j : I) :
    j ∈ (L.fiber N i).rows ↔ j ∈ L.rows ∧ Same N (L.label i) (L.label j) := by
  rw [fiber, List.mem_filter, test_iff]

theorem in_fiber {i : I} (hi : i ∈ L.rows) : i ∈ (L.fiber N i).rows :=
  (L.fiber_iff N i i).mpr ⟨hi,Same.refl _ _⟩

theorem choose_cover (l : List I) :
    ∀ i ∈ l, ∃ j ∈ L.choose N l, Same N (L.label j) (L.label i) := by
  induction l with
  | nil => exact fun _ h => False.elim (List.not_mem_nil h)
  | cons a l ih =>
    intro i hi
    simp only [choose]
    split
    · rename_i h
      rcases List.mem_cons.mp hi with rfl | hi
      · obtain ⟨j,hj,he⟩ := List.any_eq_true.mp h
        exact ⟨j,hj,((L.test_iff N _ _).mp he).symm⟩
      · exact ih i hi
    · rcases List.mem_cons.mp hi with rfl | hi
      · exact ⟨i,List.mem_cons_self,Same.refl _ _⟩
      · obtain ⟨j,hj,he⟩ := ih i hi
        exact ⟨j,List.mem_cons_of_mem _ hj,he⟩

theorem group_of {i : I} (hi : i ∈ L.rows) :
    ∃ j ∈ (L.groups N).rows, i ∈ (L.fiber N j).rows := by
  obtain ⟨j,hj,he⟩ := L.choose_cover N _ _ hi
  exact ⟨j,hj,(L.fiber_iff N j i).mpr ⟨hi,he⟩⟩

theorem choose_distinct (l : List I) : (Side.mk (L.choose N l) L.label).Distinct N := by
  induction l with
  | nil => exact ⟨List.nodup_nil, fun _ _ h => False.elim (List.not_mem_nil h)⟩
  | cons a l ih =>
    simp only [choose]
    split
    · exact ih
    rename_i h
    have hn (j : I) (hj : j ∈ L.choose N l) : ¬ Same N (L.label a) (L.label j) :=
      fun he => h (List.any_eq_true.mpr ⟨j,hj,(L.test_iff N _ _).mpr he⟩)
    refine ⟨List.nodup_cons.mpr ⟨fun ha => hn a ha (Same.refl _ _), ih.1⟩, ?_⟩
    intro i j hi hj he
    rcases List.mem_cons.mp hi with rfl | hi' <;> rcases List.mem_cons.mp hj with rfl | hj'
    · rfl
    · exact (hn j hj' he).elim
    · exact (hn i hi' he.symm).elim
    · exact ih.2 hi' hj' he

theorem groups_distinct : (L.groups N).Distinct N := L.choose_distinct N _

theorem groups_common (h : L.Common K) : (L.groups N).Common K :=
  fun _ _ hi hj => h ((L.groups_sub N).subset hi) ((L.groups_sub N).subset hj)

theorem fiber_distinct (h : L.Distinct M) (i : I) : (L.fiber N i).Distinct M :=
  ⟨h.1.filter _, fun _ _ ha hb => h.2 (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1⟩

theorem fiber_common (i : I) : (L.fiber N i).Common N :=
  fun _ _ ha hb => ((L.fiber_iff N _ _).mp ha).2.symm.trans ((L.fiber_iff N _ _).mp hb).2

end Side

end GI.Tables.Label
