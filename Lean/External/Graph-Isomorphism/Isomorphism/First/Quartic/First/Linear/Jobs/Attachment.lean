module

public import GIReduce.Vector.Homogeneous.Quartic.Attachment.Order
public import Isomorphism.First.Quartic.First.Linear.Jobs.Vector
public import GIReduce.Vector.Homogeneous.Quartic.Split.Enlarged

@[expose] public section

/-!
# The attachment sent after a homogeneous split

The order of the labels comes from a breadth first traversal of the
generator action starting at the chosen block. Both the projectors and
the rectangular table use this order. No choice of an enumeration of
the type of labels enters the word.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Quartic GI.Tasks

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}

def childWord (a : Child R t e) :=
  vectorWord a.frame a.problem j.measure a.pair.source a.pair.target

variable (a : FullAttachment R t e)

abbrev labels : List a.labels := AttachmentOrder.rows (I := a.labels)

theorem labels_orbit :
    let ρ := a.parent.problem.onBlocks a.system
    labels a = (Sift.orbitReps ρ a.base a.parent.frame.gens).map (ρ.act a.base) := rfl

theorem labels_full (i : a.labels) : i ∈ labels a :=
  AttachmentOrder.complete i

theorem labels_length : (labels a).length ≤ Fintype.card a.labels :=
  (AttachmentOrder.length (I := a.labels)).le

def label (i : a.labels) := (labels a).idxOf i

theorem label_number (i : a.labels) :
    (AttachmentOrder.number i).val = label a i := rfl

theorem label_injective : Function.Injective (label a) := by
  intro i k h
  have he : (⟨_,List.idxOf_lt_length_of_mem (labels_full a i)⟩ : Fin (labels a).length) =
      ⟨_,List.idxOf_lt_length_of_mem (labels_full a k)⟩ := Fin.ext h
  simpa only [List.idxOf_get] using congrArg (labels a).get he

def projectors := (labels a).map fun i => linearRows a.parent.frame (a.system.cut i)

def blockImages := a.parent.frame.gens.map fun g =>
  (labels a).map fun i => label a ((a.parent.problem.onBlocks a.system).act i g)

def table := (labels a).map fun i => (labels a).map fun k =>
  (a.cells i k).data.map (GeneratorCoset.project (cover a.parent.frame))

def attachmentWord : Bits :=
  let n := Fintype.card a.parent.points
  childWord a.parent ++ Codec.nat.put (label a a.base) ++
  Codec.nat.list.list.list.put (projectors a) ++ Codec.nat.list.list.put (blockImages a) ++
  (Payload.cosetCodec n).option.list.list.put (table a) ++
  (Codec.permutation n).list.put (a.relations.map (fun g => cover a.parent.frame g.val))

end GI.Quartic.Large.Linear.Jobs
