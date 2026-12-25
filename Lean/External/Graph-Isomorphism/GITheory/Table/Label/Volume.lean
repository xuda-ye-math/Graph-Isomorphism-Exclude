module

public import GITheory.Table.Label.Weights

@[expose] public section

/-!
# Counting rectangular visits, including empty tables

A call pays for at least one cell, so even an empty input can fund its
setup and padding. Each grouped pair is formed from two nonempty fibers.
In a refinement the distinguished source and each chosen target
representative also belong to their own fibers. Thus the area estimates
continue to hold for the adjusted count.
-/

namespace GI.Tables.Label.Side

variable {H I J : Type*} [Group H] (L : Side H I) (R : Side H J)

def volume := max 1 (L.area R)

omit [Group H] in
theorem volume_pos : 1 ≤ L.volume R := le_max_left _ _

omit [Group H] in
theorem area_le_volume : L.area R ≤ L.volume R := le_max_right _ _

variable (N : Subgroup H) [DecidablePred (· ∈ N)]

theorem grouped_volume : (L.groups N).volume (R.groups N) ≤ L.volume R :=
  max_le (L.volume_pos R) ((L.grouped_area R N).trans (L.area_le_volume R))

theorem fiber_volume {i : I} {j : J} (hi : i ∈ L.rows) (hj : j ∈ R.rows) :
    (L.fiber N i).volume (R.fiber N j) = (L.fiber N i).area (R.fiber N j) :=
  max_eq_right (Nat.mul_pos (List.length_pos_of_mem (L.in_fiber N hi))
    (List.length_pos_of_mem (R.in_fiber N hj)))

theorem fibers_volume :
    (((L.groups N).rows ×ˢ (R.groups N).rows).map fun p =>
      (L.fiber N p.1).volume (R.fiber N p.2)).sum ≤ L.volume R := by
  have he (p : I × J) (hp : p ∈ (L.groups N).rows ×ˢ (R.groups N).rows) :=
    L.fiber_volume R N ((L.groups_sub N).subset (List.mem_product.mp hp).1)
      ((R.groups_sub N).subset (List.mem_product.mp hp).2)
  rw [List.map_congr_left he]
  exact (L.fibers_area R N).trans (L.area_le_volume R)

theorem fragment_volume (l : List H) {u : I × H} (hu : u ∈ (L.fragments l).rows) :
    ((targets R N l).map fun v =>
      ((L.fragments l).fiber N u).volume ((R.fragments l).fiber N v)).sum ≤
        l.length ^ 2 * L.volume R := by
  have he (v : J × H) (hv : v ∈ targets R N l) :=
    (L.fragments l).fiber_volume (R.fragments l) N hu
      (((R.fragments l).groups_sub N).subset hv)
  rw [List.map_congr_left he]
  exact (L.fragment_area R N l u).trans (Nat.mul_le_mul_left _ (L.area_le_volume R))

end GI.Tables.Label.Side
