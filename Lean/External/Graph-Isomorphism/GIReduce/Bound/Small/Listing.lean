module

public import GITheory.Group.Services.Search.Small
public import GITheory.Table.Fixed.Coordinates.Numbering
public import GITheory.Bound.Intersection.Short

@[expose] public section

/-!
# Enumerating a small quotient of a permutation cover

Sift twice, in the cover and its denominator, before invoking the
regular traversal. The list is used only in the branch where its size
fits the cap. The complexity of this branch is independent of the
order of the permutation cover.
-/

namespace GI.Faithful.TopBase

open GI.Service GI.Tables.Fixed

variable {d : ℕ} (J : TopBase d)

def domain : Domain J.cover.group (Fin J.degree) where
  ρ := RightAction.ofPerm J.cover.group.subtype
  faithful := by rw [RightAction.toPerm_ofPerm]; exact J.cover.group.subtype_injective
  points := List.finRange _
  covers := List.mem_finRange
  nodup := List.nodup_finRange _

def order :=
  J.domain.order J.cover.generators / J.domain.order J.cover.relations

theorem order_eq : J.order = Nat.card J.cover.denote := by
  rw [order,Domain.order_eq,Domain.order_eq,J.cover.generated,J.cover.denominator_generated,
    Subgroup.card_top,← J.cover.order,Nat.mul_div_cancel_left _ Nat.card_pos]

abbrev member : DecidablePred (· ∈ J.cover.denominator) :=
  fun g => decidable_of_iff (Sift.fastMember J.domain.ρ J.domain.points J.cover.relations g = true)
    ((Sift.fastMember_correct _ J.domain.faithful _ J.domain.covers _ _).trans
      (by rw [J.cover.denominator_generated]))

abbrev eqDenote : DecidableEq J.cover.denote :=
  letI := J.member
  inferInstance

def listing : List J.cover.denote :=
  letI := J.eqDenote
  Numbering.elements (J.cover.generators.map J.cover.project) J.order

theorem covers (t : J.cover.denote) : t ∈ J.listing := by
  let _ := J.eqDenote
  exact Numbering.complete _ _ J.cover.generators_project J.order_eq.symm t

theorem distinct : J.listing.Nodup := by
  let _ := J.eqDenote
  exact Numbering.distinct _ _

abbrev enumeration : Fintype J.cover.denote :=
  letI := J.eqDenote
  Fintype.ofList J.listing J.covers

theorem length : J.listing.length = J.order := by
  let _ := J.eqDenote
  let e := Numbering.lookup _ _ J.cover.generators_project J.order_eq.symm
  exact (Nat.card_fin _).symm.trans ((Nat.card_congr e.symm).trans J.order_eq.symm)

end GI.Faithful.TopBase
