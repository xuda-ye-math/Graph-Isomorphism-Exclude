module

public import GITheory.Bound.Small.Both
public import GITheory.Bound.Intersection.Short

@[expose] public section

/-!
# Relative indices in a quotient

Full preimages have the same relative indices as the two image
subgroups. Thus a small image subgroup, a small image index, or a
small entire quotient all suffice for the bounded comparison.
-/

namespace GI.Faithful.Relative

variable {G T : Type} [Group G] [Group T] (a b : GeneratorCoset G)
    (p : G →* T) (ha : p.ker ≤ subgroup a) (hb : p.ker ≤ subgroup b)

include ha hb in
theorem projected :
    smaller (a.project p) (b.project p) = smaller a b := by
  unfold smaller index subgroup GeneratorCoset.project
  simp only [listGroup_map,Subgroup.relIndex_map_map,sup_eq_left.mpr ha,sup_eq_left.mpr hb]

include ha hb in
theorem covered [Finite T] :
    smaller a b ≤ Nat.card T := by
  rw [← projected _ _ p ha hb]
  exact (order_le _ _).trans (Subgroup.card_le_card_group _)

theorem internal {d : ℕ} (j : Internal d) : smaller j.left j.right ≤ Nat.card j.cover.denote :=
  covered _ _ j.cover.project (by rw [j.cover.ker_project]; exact j.left_full)
    (by rw [j.cover.ker_project]; exact j.right_full)

theorem top {d : ℕ} (t : TopQuestion d) :
    smaller ((t.left.project (Wreath.map _ t.J.cover.project)))
      (t.right.project (Wreath.map _ t.J.cover.project)) = smaller t.left t.right :=
  projected _ _ _ t.left_full t.right_full

theorem large {cap : ℕ} (h : cap < smaller a b) [Finite G] :
    cap < Nat.card (subgroup a) ∧ cap < Nat.card (subgroup b) ∧
      cap < (subgroup a).index ∧ cap < (subgroup b).index := by
  have he : smaller a b = smaller b a := min_comm _ _
  have h' := h.trans_eq he
  exact ⟨h.trans_le (order_le _ _),h'.trans_le (order_le _ _),
    h'.trans_le (index_le _ _),h.trans_le (index_le _ _)⟩

end GI.Faithful.Relative
