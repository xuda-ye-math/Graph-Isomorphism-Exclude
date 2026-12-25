module

public import Isomorphism.First.Quartic.First.Short

@[expose] public section

/-!
# Recovering the kernel generators from the installed vector

The second column of each row starts with the original list, including
its order and repetitions. The suffix contains one entry per relation.
The decoder only needs the degree and the relation count. It reads the
row count from the word itself.
-/

namespace GI.Quartic.Large.Linear

open GI.RAM GI.RAM.FrameTable GI.Faithful GI.Faithful.Ordinary

abbrev Row (n : ℕ) := List (Window.Table n × Window.Table n)

def decodeRows (n : ℕ) (v : Bits) :=
  (((Codec.permutation n).pair (Codec.permutation n)).list.list).decode v

def column {n : ℕ} (count : ℕ) (row : Row n) :=
  (row.map Prod.snd).take (row.length-count)

def decodeRoots (n count : ℕ) (v : Bits) :=
  ((decodeRows n v).bind fun rows => rows[0]?).map (column count)

variable {d : ℕ} {j : Internal d} {F H : Frame j}

theorem rows (F : Frame j) :
    decodeRows j.degree (installedVector F) = some (List.ofFn (lookupList F)) := by
  exact Codec.decode_put _ _

theorem row_count (hw : installedVector F = installedVector H) : F.m = H.m := by
  have h := (rows F).symm.trans ((congrArg (decodeRows j.degree) hw).trans (rows H))
  simpa only [List.length_ofFn] using congrArg List.length (Option.some.inj h)

theorem column_eq (F : Frame j) (i : Fin F.m) :
    column j.cover.relations.length (lookupList F i) = roots F := by
  have h : F.rels.length = j.cover.relations.length := by
    simpa only [relations,List.length_map] using
      (congrArg List.length (relations_eq F)).symm
  rw [column,lookup_eq,roots_eq,List.length_append,List.length_map,List.length_map,h,
    Nat.add_sub_cancel,List.map_append,List.map_map]
  rw [List.take_append_of_le_length (by simp),List.take_of_length_le (by simp)]
  rfl

theorem decodeRoots_eq (hm : 0 < F.m) :
    decodeRoots j.degree j.cover.relations.length (installedVector F) = some (roots F) := by
  rw [decodeRoots,rows,Option.bind_some,List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hm),
    List.getElem_ofFn,Option.map_some,column_eq]

theorem generators_eq (hm : 0 < F.m) (hw : installedVector F = installedVector H) :
    F.generators = H.generators := by
  have hn : 0 < H.m := (row_count hw) ▸ hm
  apply List.map_injective_iff.mpr j.cover.group.subtype_injective
  exact Option.some.inj ((decodeRoots_eq hm).symm.trans
    ((congrArg (decodeRoots j.degree j.cover.relations.length) hw).trans (decodeRoots_eq hn)))

theorem kernel_eq (hm : 0 < F.m) (hw : installedVector F = installedVector H) :
    F.kernel = H.kernel := by
  rw [← F.generated,← H.generated,generators_eq hm hw]

end GI.Quartic.Large.Linear
