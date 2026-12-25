module

public import GIReduce.Vector.Homogeneous.Quartic.Attachment.Pullback
public import GIReduce.Vector.Homogeneous.Quartic.Attachment.Completion
public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Adjust

@[expose] public section

/-!
# Returning a compressed transporter on the parent cover

The preliminary reply is lifted through the invisible subgroup before
returning along the simultaneous embedding. Sifting on the original
point set gives the desired size bound for every transcript.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Relative

open GI.FiniteAlgebra GI.Abelian GI.FiniteAlgebra.Transport GI.Vector.Homogeneous.Split

variable {p d u w t : ℕ} [Fact p.Prime] {P I : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    (A : Relative N u w t) (S : System A.linear A.top.ker I) [Fintype I] [AttachmentOrder I]

open GI.Abelian.Preliminary GI.Vector.Affine.Frame

variable [DecidableEq I] (o : I) (y : N.VectorPair)

theorem diagonal_onto : Function.Surjective
    ((A.baseRows S o y).outer.comp (A.diagonal S o y)) :=
  (A.visible S).rangeRestrict_surjective

abbrev chartGroup := ((A.baseRows S o y).numberRows (A.baseView S o)).range

variable [DecidableEq P] (r : List (A.fix S o)) (hr : listGroup r = (A.jointCover S o).ker)
    (a : I → I → N.Clipped) (h : A.ExactCells S y a) (c : GeneratorCoset (A.visible S).range)

def syncTest : Test (A.chartGroup S o y) :=
  (A.roster S o r hr y).test (A.baseView S o) (A.diagonal S o y) N.gens
    (A.restored S o a h c)

def syncReply (ans : Tables.Answer (A.chartGroup S o y)) : N.Clipped :=
  Coordinate.compress N ((A.roster S o r hr y).recover (A.baseView S o)
    (A.diagonal S o y) N.gens N.domain (A.restored S o a h c) ans)

theorem syncReply_good (hc : c.solutions = Matches (A.newBlocks S) (A.projectEntries S a))
    (ans : Tables.Answer (A.chartGroup S o y))
    (ha : (A.syncTest S o y r hr a h c).Correct ans) :
    y.Good (A.syncReply S o y r hr a h c ans).data := by
  refine ⟨?_,(A.syncReply S o y r hr a h c ans).short⟩
  rw [syncReply,Coordinate.compress_exact]
  exact ((A.roster S o r hr y).recover_exact (A.baseView S o)
    (A.baseFactors S o y) (A.baseView_supported S o y) (A.roster_hidden S o r hr y)
    (A.diagonal S o y) N.gens N.domain (A.restored S o a h c)
    (A.restored_exact S o a h c hc) N.generated (A.diagonal_onto S o y) ans ha).trans
      (A.diagonal_exact S o y)


end GI.Vector.Homogeneous.Relative

