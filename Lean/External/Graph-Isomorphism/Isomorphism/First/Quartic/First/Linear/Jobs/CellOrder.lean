module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Attachment
public import GIReduce.Vector.Homogeneous.Quartic.Split.Script

@[expose] public section

/-!
# The split transcript and the physical table have the same order

The row traversal in the attachment is the traversal used by the
recursive controller. The serialized table contains exactly one
cell for each request in that traversal, including zero cases.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Quartic GI.Tasks

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}

variable (a : FullAttachment R t e)

theorem labels_agree :
    labels a = Script.labels a.parent.problem a.system a.base := rfl

theorem labels_exact : (labels a).length = Fintype.card a.labels :=
  Script.labels_length a.parent.problem a.system a.base

theorem labels_nodup : (labels a).Nodup :=
  Script.labels_nodup a.parent.problem a.system a.base

private theorem flatten_pairs {I V : Type} (xs ys : List I) (f : I → I → V) :
    (xs.map (fun x => ys.map (f x))).flatten =
      (xs ×ˢ ys).map (fun p => f p.1 p.2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.flatten_cons,List.product_cons,List.map_append,List.map_map,ih]
    rfl

theorem attachment_order :
    (table a).flatten =
      (Script.pairs a.parent.problem a.system a.base).map (fun p =>
        (a.cells p.1 p.2).data.map (GeneratorCoset.project (cover a.parent.frame))) := by
  rw [table,Script.pairs,← labels_agree]
  exact flatten_pairs _ _ (fun i j =>
    (a.cells i j).data.map (GeneratorCoset.project (cover a.parent.frame)))

theorem attachment_count :
    (table a).flatten.length = Fintype.card a.labels ^ 2 := by
  rw [attachment_order,List.length_map,Script.pairs_length]

end GI.Quartic.Large.Linear.Jobs
