module

public import GIReduce.LogSquared.Positions.TreeDualDetectMutual

@[expose] public section

/-! # A double normal closure and its two invariance relations -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
open Function Subgroup GI.RadicalFree GI.LogSquared.Models
open scoped _root_.Classical
variable {G H : Type} [Group G] [Group H] {b : ℕ}

abbrev hull (x : G) := normalClosure ({x} : Set G)
def inner (x : G) : hull x := ⟨x,subset_normalClosure (Set.mem_singleton _)⟩
def twice (x : G) := (hull (inner x)).map (hull x).subtype

theorem self (x : G) : x ∈ twice x :=
  ⟨inner x,(inner (inner x)).property,rfl⟩

theorem under (x : G) : twice x ≤ hull x := map_subtype_le _

theorem normal (x : G) : hull x ≤ normalizer (twice x : Set G) := by
  apply (normal_subgroupOf_iff_le_normalizer (under x)).mp
  have eq : (twice x).subgroupOf (hull x) = hull (inner x) :=
    map_injective (hull x).subtype_injective (map_subgroupOf_eq_of_le (under x))
  rw [eq]
  infer_instance

theorem bound {x : G} {A : Subgroup G} (h : x ∈ A) (n : hull x ≤ normalizer (A : Set G)) :
    twice x ≤ A := by
  have _ : (A.subgroupOf (hull x)).Normal := normal_subgroupOf_of_le_normalizer n
  exact map_le_iff_le_comap.mpr (show hull (inner x) ≤ A.subgroupOf (hull x) from
    normalClosure_le_normal (Set.singleton_subset_iff.mpr h))

theorem nest {x : G} {E : Subgroup G} [E.Normal] (h : x ∈ E) : hull x ≤ E :=
  normalClosure_le_normal (Set.singleton_subset_iff.mpr h)

theorem touch [Finite G] {x : G} {A : Subgroup G} (h : Large b A)
    (n : hull x ≤ normalizer (A : Set G)) (e : ¬ A ≤ centralizer (twice x : Set G)) :
    A ≤ twice x := by
  have i : A ≤ hull x := h.absorb n (by rw [normalizer_eq_top]; exact le_top)
    (fun k => e (k.trans (centralizer_le (under x))))
  exact h.absorb ((under x).trans n) (i.trans (normal x)) e

end GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
end
