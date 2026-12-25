module

public import GIReduce.Vector.Homogeneous.Quartic.Split.Full
public import GIReduce.Vector.Homogeneous.Quartic.Attachment.Joint

@[expose] public section

/-!
# The mixed profile of the numbered preliminary extension

One common block stabilizer supplies all factors. Numbering the joint
top on the old points and block labels does not change its order.
Consequently the original path pays for the realized extension, with
the original vector mass and no dependence on the cell answers.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Relative

open GI.Abelian GI.Vector.Homogeneous.Split GI.Faithful.Ordinary.Frame.Mixed

variable {p d u w t : ℕ} [Fact p.Prime] {P I : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (A : Relative N u w t) (S : System A.linear A.top.ker I) (o : I) [Fintype I]

abbrev blockWeights (p u : ℕ) (I : Type) [Fintype I] :=
  fun _ : I => Vector.bits p (u / Fintype.card I)

section

variable [AttachmentOrder I]

def visibleState :=
  Preliminary.state (A.fullFactors S o) (blockWeights p u I) (A.visible S).range w
    (t + Fintype.card I + Fintype.card I * w) (t + Fintype.card I)

theorem visibleState_eq : A.visibleState S o = A.attachmentFull S o := by
  unfold visibleState attachmentFull Preliminary.state
  rw [A.visible_order S]

end

include S o in
theorem block_total : Preliminary.total (blockWeights p u I) = A.profile.mass :=
  A.attachmentFull_mass S o

theorem block_admissible (i : I) :
    Preliminary.Admissible (A.fullFactors S o i) (blockWeights p u I i) :=
  A.attachment_admissible S o

include A S o in
theorem block_count : Fintype.card I ≤ Preliminary.total (blockWeights p u I) :=
  Vector.attachment_count (Fact.out : p.Prime).one_lt (A.degree_positive S o)

include A S o in
theorem block_nonempty : 1 ≤ Preliminary.total (blockWeights p u I) :=
  (Fintype.card_pos_iff.mpr ⟨o⟩).trans_le (A.block_count S o)

end GI.Vector.Homogeneous.Relative
