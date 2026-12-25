module

public import GIReduce.Bound.LogSquared.Wide.Select

@[expose] public section

/-!
# Physical tests for the first two exits of the ordinary traversal

The first test is subgroup inclusion in the ambient permutation group.
The next two lemmas identify the exact choices made after testing.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.Faithful GI.Faithful.Ordinary
variable {n : ℕ} {j : Internal n} (F : Frame j)

theorem pure_flag :
    (listGroup (F.generators.map j.cover.group.subtype) ≤
      listGroup (j.cover.relations.map j.cover.group.subtype)) ↔ Origin.pureTest F = true := by
  rw [listGroup_map, listGroup_map, F.generated, j.cover.denominator_generated,
    Subgroup.map_le_map_iff_of_injective j.cover.group.subtype_injective, Origin.pure_iff F]
  exact ⟨fun h => le_antisymm h F.full, le_of_eq⟩

theorem pure_select (c : Rules) (w p : ℕ) (hd : 5 ≤ n) (h : Origin.pureTest F = true) :
    Origin.choose F c w p hd =
      some (Origin.empty F c w p ((Origin.pure_iff F).mp h)) := by
  rw [Origin.choose, dite_eq_left h]

theorem orbit_select (c : Rules) (w p : ℕ) (hd : 5 ≤ n)
    (h : ¬ Origin.pureTest F = true)
    (ht : Origin.count j + 1 ≤ Origin.allowance F c hd) (he : Origin.separates j F) :
    Origin.choose F c w p hd = some (Origin.orbit F c w p hd he ht) := by
  rw [Origin.choose, dite_eq_right h, dite_eq_left ht, dite_eq_left he]

end GI.LogSquared.Wide.Wire
