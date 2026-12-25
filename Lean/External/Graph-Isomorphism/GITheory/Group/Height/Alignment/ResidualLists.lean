module

public import GITheory.Group.Height.Alignment.Generators

@[expose] public section

/-!
# One common residual filtration supplies the lists

Each selected product is the image of the residual of the whole top
kernel at the original row level. At unselected rows use empty lists.
-/

namespace GI.Height.Alignment

open Function GI.Faithful.Linked Subgroup

namespace Links

variable {K I : Type} [Group K] {A : I → Type} [∀ i, Group (A i)] (L : Links K A)

theorem selected_iff (i : I) :
    L.Selected i ↔ ∀ j, ¬ (L.remainder j).ker ≤ (L.main i).ker := by
  refine ⟨fun h => h.1,fun h => ?_⟩
  by_contra hn
  obtain ⟨j,hj⟩ := unselected_below hn
  exact h j hj

end Links

variable {G Q I X : Type} [Group G] [Group Q] [DecidableEq I] {P : Projection G Q I X}

namespace Copies

def keep (b : I → Bool) (l : I → List P.top.ker) (i : I) : List P.top.ker :=
  if b i then l i else []

def residualLists (P : Projection G Q I X) (order : List I)
    (sel : I → Bool) (l : I → List P.top.ker) :=
  relations P order (keep (P := P) sel l)

theorem residualLists_length (P : Projection G Q I X) (order : List I)
    (sel : I → Bool) (l : I → List P.top.ker) :
    (residualLists P order sel l).length ≤ (order.map fun i => (l i).length).sum := by
  rw [residualLists,relations_length]
  induction order with
  | nil => exact le_rfl
  | cons i t ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact Nat.add_le_add (by unfold keep; split <;> simp) ih

end Copies

namespace Schedule

variable [Finite G] {Φ : ℝ} (s : Schedule P Φ)
    (l : I → List P.top.ker) (hl : ∀ i, listGroup (l i) = residual (s.level i) P.top.ker)

omit [DecidableEq I] in
theorem selected_eq {i : I} (h : s.links.Selected i) :
    s.links.W i = residual (s.level i) (P.original.Factor i) := by
  have hn := h.marked
  rw [s.cut_eq] at hn ⊢
  rw [cut,ite_eq_left (marked_of_cut_ne hn)]

include hl

omit [DecidableEq I] in
theorem residual_image (i : I) : (listGroup (l i)).map (P.original.coordinate i) =
    residual (s.level i) (P.original.Factor i) := by
  rw [hl]
  exact residual.map (P.original.coordinate i) (QuotientGroup.mk'_surjective _) _

omit [DecidableEq I] in
theorem keep_image (b : I → Bool) (i : I) (V : Subgroup (P.original.Factor i))
    (hon : b i = true → V = residual (s.level i) (P.original.Factor i))
    (hoff : b i ≠ true → V = ⊥) :
    (listGroup (Copies.keep (P := P) b l i)).map (P.original.coordinate i) = V := by
  by_cases h : b i = true
  · rw [Copies.keep,ite_eq_left h,hon h]
    exact s.residual_image l hl i
  rw [Copies.keep,ite_eq_right h,hoff h]
  have he : listGroup ([] : List P.top.ker) = ⊥ := by
    simp [listGroup]
  rw [he]
  exact Subgroup.map_bot (P.original.coordinate i)

theorem residualLists_eq [Finite I] (order : List I) (ho : ∀ i, i ∈ order)
    (sel : I → Bool) (hs : ∀ i, sel i = true ↔ s.links.Selected i) :
    listGroup (Copies.residualLists P order sel l) = s.denominator := by
  apply s.relations_eq order ho
  intro i
  apply s.keep_image l hl
  · intro h
    exact (s.links.removed_of_selected ((hs i).mp h)).trans (s.selected_eq ((hs i).mp h))
  exact fun h => s.links.removed_of_unselected (mt (hs i).mpr h)

end Schedule
end GI.Height.Alignment
