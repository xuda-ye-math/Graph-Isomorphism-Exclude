module

public import GIReduce.Vector.Affine.Search.Atom

@[expose] public section

/-!
# Descending a solvable section without a chief series

At each step adjoin the denominator back to the derived subgroup.
Perfectness is detected by a single inclusion test. The last
nontrivial section of a solvable group is abelian.
-/

namespace GI.Vector.Affine.Search.Node

open GI.Service GI.ChiefStep Subgroup

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (B U : Node G (Fintype.card X))
    (s : List G) (hs : listGroup s = ⊤)

def derivedOver := B.join D (U.derived D s hs)

theorem section_perfect :
    U.group ≤ (B.derivedOver D U s hs).group ↔
    Group.IsPerfect (sectionGroup B.group U.group) := by
  let q := QuotientGroup.mk' B.group
  rw [Subgroup.isPerfect_iff,← map_commutator,le_antisymm_iff]
  have ht : ⁅U.group,U.group⁆.map q ≤ U.group.map q := map_mono (commutator_le_self _)
  rw [and_iff_right ht,map_le_iff_le_comap,comap_map_eq,QuotientGroup.ker_mk',sup_comm]
  rfl

omit [DecidableEq X] [DecidableEq G] in
theorem section_nontrivial (h : B.group < U.group) :
    Nontrivial (sectionGroup B.group U.group) :=
  (sectionGroup B.group U.group).nontrivial_iff_ne_bot.mpr fun he =>
    h.not_ge (((Subgroup.map_eq_bot_iff _).mp he).trans (QuotientGroup.ker_mk' _).le)

theorem section_abelian (he : (B.derivedOver D U s hs).group ≤ B.group) :
    IsMulCommutative (sectionGroup B.group U.group) := by
  let q := QuotientGroup.mk' B.group
  have hl : ⁅U.group,U.group⁆ ≤ B.group := le_sup_right.trans he
  have hc := (Subgroup.map_eq_bot_iff (f := q) _).mpr (hl.trans (QuotientGroup.ker_mk' _).ge)
  rw [map_commutator,commutator_eq_bot_iff_le_centralizer] at hc
  rw [isMulCommutative_iff]
  exact fun a b => Subtype.ext (mem_centralizer_iff.mp (hc b.property) a.val a.property)

theorem decreases (h : B.group < U.group)
    (he : Group.IsSolvable (sectionGroup B.group U.group)) :
    (B.derivedOver D U s hs).group < U.group := by
  refine lt_of_le_not_ge (sup_le h.le (commutator_le_self _)) ?_
  intro hl
  have := (B.section_perfect D U s hs).mp hl
  have := B.section_nontrivial U h
  exact Group.IsPerfect.not_isSolvable _ he

omit [DecidableEq X] [DecidableEq G] in
theorem soluble_subsection {W : Node G (Fintype.card X)}
    (he : Group.IsSolvable (sectionGroup B.group U.group)) (hw : W.group ≤ U.group) :
    Group.IsSolvable (sectionGroup B.group W.group) :=
  Group.isSolvable_of_isSolvable_injective
    (inclusion_injective (map_mono (f := QuotientGroup.mk' B.group) hw))

end GI.Vector.Affine.Search.Node
