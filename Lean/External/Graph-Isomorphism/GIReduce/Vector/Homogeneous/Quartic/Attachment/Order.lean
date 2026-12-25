module

public import GIReduce.Vector.Homogeneous.Quartic.Split.Enlarged
public import GIReduce.Vector.Homogeneous.Quartic.Split.Order

@[expose] public section

/-!
# One order for all synchronized attachment coordinates

Each internal chart uses a list of labels and an equivalence taking a
label to its position. The only instance for actual attachment jobs
is the same breadth-first traversal used by the split controller.
-/

noncomputable section

namespace GI

class AttachmentOrder (I : Type) [Fintype I] where
  rows : List I
  length : rows.length = Fintype.card I
  number : I ≃ Fin (Fintype.card I)
  read : ∀ i, rows.get ((number i).cast length.symm) = i

namespace AttachmentOrder

variable {I : Type} [Fintype I]

theorem complete [AttachmentOrder I] (i : I) : i ∈ rows (I := I) := by
  simpa only [read i] using List.get_mem (rows (I := I)) ((number i).cast length.symm)

variable [DecidableEq I]

@[instance_reducible] def ofList (l : List I) (hl : l.length = Fintype.card I)
    (full : ∀ i, i ∈ l) (unique : l.Nodup) : AttachmentOrder I where
  rows := l
  length := hl
  number := {
    toFun i := ⟨_,(List.idxOf_lt_length_of_mem (full i)).trans_eq hl⟩
    invFun j := l.get (j.cast hl.symm)
    left_inv i := List.idxOf_get (List.idxOf_lt_length_of_mem (full i))
    right_inv j := Fin.ext (List.get_idxOf unique (j.cast hl.symm)) }
  read i := List.idxOf_get (List.idxOf_lt_length_of_mem (full i))

end AttachmentOrder

namespace Faithful.Ordinary.Frame.Quartic.FullAttachment

variable {d e : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    (a : FullAttachment R t e)

instance ordered : AttachmentOrder a.labels :=
  AttachmentOrder.ofList (Script.labels a.parent.problem a.system a.base)
    (Script.labels_length _ _ _) (Script.labels_full _ _ _) (Script.labels_nodup _ _ _)

theorem order_rows :
    AttachmentOrder.rows (I := a.labels) = Script.labels a.parent.problem a.system a.base := rfl

theorem order_number (i : a.labels) :
    (AttachmentOrder.number i).val = (Script.labels a.parent.problem a.system a.base).idxOf i := rfl

end Faithful.Ordinary.Frame.Quartic.FullAttachment
end GI
