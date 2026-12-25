module

public import GITheory.Group.Services.Search.Lifts

@[expose] public section

/-!
# Stopping when the action on the kernel orbits is faithful

The image of the block action has a generator for each source
generator. The paired stabilizer chain provides their inverse map
on arbitrary elements of the image.
-/

namespace GI.Service.Partition

open Subgroup

variable {G T X : Type} [Group G] [Group T] {D : Domain G X} (P : Partition D)

def imageDomain : Domain P.action.toPerm.range (Quotient P.r) where
  ρ := RightAction.ofPerm P.action.toPerm.range.subtype
  faithful := by rw [RightAction.toPerm_ofPerm]; exact Subgroup.subtype_injective _
  points := P.points
  covers := P.covers
  nodup := List.nodup_dedup _

variable [Fintype X] [DecidableEq X] [DecidableEq G] (s : List G) (hs : listGroup s = ⊤)
    (φ : G →* T) (hne : φ.ker ≠ ⊤) (hr : φ.range.IsSubnormal)

def exposure (he : P.action.toPerm.ker = φ.ker) : Exposure φ (Fintype.card X) := by
  let f := P.action.toPerm.rangeRestrict
  have hf := P.action.toPerm.rangeRestrict_surjective
  have hker : f.ker = φ.ker := P.action.toPerm.ker_rangeRestrict.trans he
  have ht : listGroup (D.reduce s) = ⊤ := (D.reduce_eq s).trans hs
  refine {
    X := Quotient P.r
    fintype := inferInstance
    eq := inferInstance
    degree := Fintype.card_le_of_surjective _ Quotient.mk_surjective
    points := P.points
    covers := P.covers
    nodup := List.nodup_dedup _
    A := P.action.toPerm.range
    nontrivial := ?_
    gens := (D.reduce s).map f
    generated := ?_
    length := ?_
    lift := D.lift P.imageDomain f s
    correct := lift_embedding f φ _ hker (D.lift_eq P.imageDomain f s hs hf) hr }
  · by_contra! h
    apply hne
    rw [← hker]
    exact top_unique (fun g _ => MonoidHom.mem_ker.mpr (Subsingleton.elim (f g) 1))
  · rw [listGroup_map,ht,Subgroup.map_top,MonoidHom.range_eq_top_of_surjective _ hf]
  · rw [List.length_map]
    exact D.reduce_bound s

end GI.Service.Partition
