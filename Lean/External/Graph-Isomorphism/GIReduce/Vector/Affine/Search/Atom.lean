module

public import GIReduce.Vector.Affine.Search.Node

@[expose] public section

/-!
# Normal growth from a quotient atom

One nonidentity element of a simple subnormal subgroup normally
generates either a solvable image or a perfect chief section.
The quotient element itself never needs a computational equality.
-/

namespace GI.Vector.Affine.Search.Node

open GI.Service GI.ChiefStep GI.Tables.Fixed Subgroup

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (B : Node G (Fintype.card X))
    (s : List G) (hs : listGroup s = ⊤)

def atom (h : B.group ≠ ⊤) : {a : G // SimpleAt (QuotientGroup.mk' B.group a)} :=
  letI := QuotientGroup.nontrivial_iff.mpr h
  D.atom s hs (QuotientGroup.mk' B.group) (QuotientGroup.mk'_surjective _)
    B.gens (B.generated.trans (QuotientGroup.ker_mk' _).symm)

variable (a : G) (ha : SimpleAt (QuotientGroup.mk' B.group a))

include ha

theorem strict : B.group < (B.grow D s hs a).group :=
  lt_of_le_not_ge le_sup_left fun h =>
    ha.1 ((QuotientGroup.eq_one_iff a).mpr (h (B.grow_mem D s hs a)))

theorem dichotomy :
    let U := B.grow D s hs a
    Group.IsSolvable (sectionGroup B.group U.group) ∨
      Group.IsPerfect (sectionGroup B.group U.group) ∧ ChiefStep B.group U.group := by
  let _ := Finite.of_injective _ D.faithful
  let U := B.grow D s hs a
  let _ := section_normal (B := B.group) (U := U.group)
  let t : sectionGroup B.group U.group :=
    ⟨_,mem_map_of_mem (QuotientGroup.mk' B.group) (B.grow_mem D s hs a)⟩
  have h : SimpleAt t.val := ha
  have ht : Component.Spans t := by
    intro K hk he
    exact map_le_iff_le_comap.mpr (B.grow_le D s hs a
      ((QuotientGroup.ker_mk' _).symm.le.trans ((QuotientGroup.mk' _).ker_le_comap K)) he)
  exact (h.spans ht).imp_right fun h₁ =>
    ⟨h₁.1,Component.chief (B.strict D s hs a ha) h₁.2⟩

end GI.Vector.Affine.Search.Node
