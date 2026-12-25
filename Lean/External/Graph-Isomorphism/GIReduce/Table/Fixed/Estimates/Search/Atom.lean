module

public import GITheory.Group.Services.Search.Quotient
public import GIReduce.Table.Fixed.Split.Search

@[expose] public section

/-!
# An executable atom for each nontrivial node section

Use the short generators of the upper and lower nodes as source and
kernel generators. The degree bound comes from the ambient image.
The search does not need a prior test for perfectness.
-/

namespace GI.Tables.Fixed.Node

open GI.ChiefStep GI.Service

variable {d k : ℕ} {x : ImageTask d k} (B U : Node x)

def faithfulDomain : Domain U.group (Fin x.b) where
  ρ := RightAction.ofPerm (x.P.subtype.comp U.group.subtype)
  faithful := by
    rw [RightAction.toPerm_ofPerm]
    exact x.P.subtype_injective.comp U.group.subtype_injective
  points := List.finRange x.b
  covers := List.mem_finRange
  nodup := List.nodup_finRange _

def lower (h : B.group ≤ U.group) :=
  liftList U.group B.gens (B.generated.le.trans h)

theorem lower_eq (h : B.group ≤ U.group) : listGroup (B.lower U h) =
    ((QuotientGroup.mk' B.group).subgroupMap U.group).ker := by
  rw [lower,liftList_eq,B.generated,Subgroup.ker_subgroupMap,QuotientGroup.ker_mk']

theorem lower_length (h : B.group ≤ U.group) : (B.lower U h).length ≤ x.b ^ 2 := by
  rw [lower,liftList_length]
  exact B.length

theorem nontrivial_section (h : B.group < U.group) :
    Nontrivial (sectionGroup B.group U.group) := by
  apply (Subgroup.nontrivial_iff_ne_bot _).mpr
  intro he
  have hi := (Subgroup.map_eq_bot_iff _).mp he
  rw [QuotientGroup.ker_mk'] at hi
  exact h.not_ge hi

def findAtom (h : B.group < U.group) : B.Atom U := by
  have := B.nontrivial_section U h
  let q := QuotientGroup.mk' B.group
  let l := fullList U.group U.gens U.generated
  let a := U.faithfulDomain.atom l (fullList_eq _ _ _) (q.subgroupMap U.group)
    (q.subgroupMap_surjective _) (B.lower U h.le) (B.lower_eq U h.le)
  exact ⟨a.val.val,a.val.property,mt (B.image_one U _ a.val.property).mpr a.property.1,a.property.2⟩

end GI.Tables.Fixed.Node
