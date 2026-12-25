module

public import GIReduce.Bound.Layers.Terminal
public import GITheory.Bound.Layers.Lift

@[expose] public section

/-!
# Encoding kernel transversals by their original permutation rows

A representative of an element of a layer is a single permutation
of the original cover degree. The list is constructed by traversal on
the cover, projecting to exactly the order used in the kernel solver.
-/

namespace GI.Faithful.Layer.Slice

open GI.Service GI.Tables GI.Tables.Fixed

variable {d N : ℕ} {J : TopBase d} (B U : Slice J) (h : B.group ≤ U.group)

def project : U.group →* (B.passage U h).ker :=
  (B.cover.project.comp U.group.subtype).codRestrict _ fun g => by
    rw [B.kernel U h]
    exact Subgroup.mem_map_of_mem _ g.property

def input := fullList U.group U.gens U.generated

theorem project_input : U.input.map (B.project U h) = B.generators U h := by
  apply (List.map_injective_iff.mpr (B.passage U h).ker.subtype_injective)
  have he : (U.input.map (B.project U h)).map (B.passage U h).ker.subtype =
      (U.input.map U.group.subtype).map B.cover.project := by
    rw [List.map_map,List.map_map]
    rfl
  rw [he,input,fullList,liftList_map,generators,fullList,liftList_map]

def representatives : List U.group :=
  letI := B.eqKernel U h
  Sift.stages ((Numbering.regular _).comap (B.project U h)) 1 U.input (B.width U)

theorem representatives_eq :
    (B.representatives U h).map (B.project U h) = (B.listing U h).points := by
  let _ := B.eqKernel U h
  rw [representatives,Sift.stages_map,B.project_input U h]
  rfl

theorem representatives_length : (B.representatives U h).length = B.width U := by
  rw [← List.length_map (f := B.project U h),B.representatives_eq U h,B.listing_length U h]

def rows : List (Perm J.degree) :=
  (B.representatives U h).map (J.cover.group.subtype.comp U.group.subtype)

theorem rows_injective :
    Function.Injective (J.cover.group.subtype.comp U.group.subtype) :=
  J.cover.group.subtype_injective.comp U.group.subtype_injective

def encoded := (Codec.permutation J.degree).list.put (B.rows U h)

theorem read (tail : Bits) :
    (Codec.permutation J.degree).list.read (B.encoded U h ++ tail) =
      some (B.rows U h,tail) := by simp [encoded]

theorem bits (hN : 2 ≤ N) (hs : J.degree + 1 ≤ N) (hw : B.width U ≤ N) :
    (B.encoded U h).length ≤ N^4 :=
  Size.list (m := 2) _ _ hN
    (Size.one (by rw [rows,List.length_map,B.representatives_length]; exact hw))
    (by decide) (fun _ _ => Size.permutation hs _)

end GI.Faithful.Layer.Slice
