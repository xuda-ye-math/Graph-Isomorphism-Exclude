module

public import GIReduce.Bound.Height.Supported.Generate

@[expose] public section

/-!
# Common rows after the two individual alignments

Restrict a numbered enlarged action to the subgroup computed by the
table comparison. The new top is precisely its image in the original
top. All row names, point labels and ambient degrees are retained.
-/

namespace GI.Faithful.Linked.Presented

open GI.Service

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (x : Presented d m s k n G Q)

structure Common where
  group : Subgroup x.P.hull
  generators : List x.P.hull
  generated : listGroup generators = group

namespace Common

variable {x} (C : x.Common)

def source := fullList _ _ C.generated

theorem generated_source : listGroup C.source = ⊤ := fullList_eq _ _ _

abbrev read := x.P.read.comp C.group.subtype

abbrev Top := C.read.range

def projection : Projection C.group C.Top (Fin k) (Fin n) where
  top := C.read.rangeRestrict
  onto := C.read.rangeRestrict_surjective
  rows := x.P.rows.comp C.Top.subtype
  points := x.P.value.comp C.group.subtype
  owner := x.P.owner
  moves g := x.P.value_moves g.val

def numbered : Numbered d s C.Top where
  action := x.numbered.action.comp C.Top.subtype
  injective := x.numbered.injective.comp C.Top.subtype_injective
  gens := C.source.map C.projection.top
  generated := by
    rw [listGroup_map,C.generated_source,Subgroup.map_top,
      MonoidHom.range_eq_top.mpr C.projection.onto]
  classBound := GammaHat.of_injective C.Top.subtype C.Top.subtype_injective x.numbered.classBound

def presented : Presented d (s+n) s k n C.group C.Top where
  projection := C.projection
  cover := x.permutation.comp C.group.subtype
  faithful := x.permutation_injective.comp C.group.subtype_injective
  generators := C.source
  generated := C.generated_source
  numbered := C.numbered
  bounded := GammaHat.of_surjective C.projection.points.rangeRestrict
    C.projection.points.rangeRestrict_surjective (GammaHat.of_injective C.group.subtype
      C.group.subtype_injective x.enlargement.classBound)

theorem lift_injective : Function.Injective C.projection.lift := by
  intro a b h
  apply Subtype.ext
  apply x.P.ext
  · exact congrArg (fun y => (C.projection.read y).val) h
  intro y
  exact congrArg (fun z => C.projection.value z y) h

theorem top_order [Finite Q] : Nat.card C.Top ≤ Nat.card Q :=
  Nat.card_le_card_of_injective _ C.Top.subtype_injective

end Common

end GI.Faithful.Linked.Presented
