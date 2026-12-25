module

public import GIReduce.Bound.LogSquared.BuildChain.Minimal
public import GITheory.Group.Abelian.Subdirect

@[expose] public section

/-!
# Paying only for the actual order of an abelian section
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide.BuildChain

open GI.Service GI.Tables.Fixed GI.ChiefStep GI.Vector.Affine.Search
variable {G X : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)
    (B U : Node G (Fintype.card X))

variable [Finite G]

omit [DecidableEq X] [DecidableEq G] [Finite G] in
theorem card_mul (h : B.group ≤ U.group) :
    Nat.card B.group * Nat.card (sectionGroup B.group U.group) = Nat.card U.group := by
  let q := QuotientGroup.mk' B.group
  let f := q.subgroupMap U.group
  have hk : Nat.card f.ker = Nat.card B.group := by
    rw [← Subgroup.card_map_of_injective (K := f.ker) U.group.subtype_injective]
    change Nat.card (((q.subgroupMap U.group).ker).map U.group.subtype) = _
    rw [Subgroup.ker_subgroupMap, Subgroup.subgroupOf_map_subtype,
      show q.ker = B.group from QuotientGroup.ker_mk' _, inf_eq_left.mpr h]
  have he := QuotientGroup.quotientKerEquivOfSurjective f (q.subgroupMap_surjective U.group)
  rw [← hk, ← Nat.card_congr he.toEquiv, ← Subgroup.index_eq_card]
  exact f.ker.card_mul_index


def width := D.order U.gens / D.order B.gens

omit [DecidableEq G] in
theorem width_eq (h : B.group ≤ U.group) :
    width D B U = Nat.card (sectionGroup B.group U.group) := by
  rw [width,D.order_eq,D.order_eq,U.generated,B.generated,← card_mul B U h,
    Nat.mul_div_cancel_left _ Nat.card_pos]

omit [DecidableEq G] in
theorem width_bound (h : B.group ≤ U.group)
    (ha : IsMulCommutative (sectionGroup B.group U.group)) : width D B U ≤ abelianOrder G := by
  let q := (QuotientGroup.mk' B.group).subgroupMap U.group
  have le : abelianOrder (sectionGroup B.group U.group) ≤ abelianOrder U.group := by
    rw [abelianOrder.surjection q ((QuotientGroup.mk' B.group).subgroupMap_surjective U.group)]
    exact Nat.le_mul_of_pos_left _ (abelianOrder.pos _)
  rw [abelianOrder.of_solvable] at le
  rw [width_eq D B U h]
  exact le.trans (abelianOrder.normal _)

def representatives (h : B.group ≤ U.group) : Transversal B.group U.group :=
  letI := membership D B
  Transversal.build U.gens U.generated (width D B U) (width_eq D B U h).ge

end GI.LogSquared.Wide.BuildChain
