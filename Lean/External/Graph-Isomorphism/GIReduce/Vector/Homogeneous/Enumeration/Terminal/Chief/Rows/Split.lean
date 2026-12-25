module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Rows.Decomposed
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Rows.Factor
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Split

@[expose] public section

/-!
# A section for each displayed joint row

The four active maps and the spectral matrix units preserve the
corresponding local quotient and kill its kernel. Transporting their
tensor product to the original fourth power supplies the section used
by the observable column calculation.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra Equiv Module
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] {C : N.Chief}

variable (C) (main : GI.CFSG.Factors)

open FourthPower Decompose Decompose.Effective
open scoped TensorProduct Classical

variable (r : Fin (C.jointRows main).length)

theorem rowIdem_preserves (a : C.activeSlots) :
    PreservesQuotient (((C.simpleSlots main).pieces a).four.q
      ((C.atRow main r).simpleLabel a)) (C.rowIdem main r a) := by
  let l := (C.atRow main r).simpleLabel a
  exact PreservesQuotient.four ((C.simpleSlots main).pieces a) l
    (fun k => C.activeIdem main a (l k))
    (fun k => ⟨C.activeIdem_q main a (l k),C.activeIdem_zero main a (l k)⟩)

theorem rowUnit_preserves (b : C.otherSlots) :
    PreservesQuotient ((C.indexedLines b).pieces.q ((C.atRow main r).label (.inr b)))
      (C.localUnit b ((C.jointRows main).get r (.inr b))) := by
  have he : (C.atRow main r).label (.inr b) =
      C.lineKeys b ((C.jointRows main).get r (.inr b)) :=
    congrFun (C.atRow_label main r) (.inr b)
  rw [he]
  exact PreservesQuotient.unit (C.indexedLines b).b _

abbrev rowPieces (i : C.activeSlots ⊕ C.otherSlots) :
    Pieces N.powerBase.K (Space N.powerBase.K (Fin (C.refinement.dim i) → N.powerBase.K)) :=
  (C.jointScheme main).pieces i

theorem rowFactors_preserve (i : C.activeSlots ⊕ C.otherSlots) :
    PreservesQuotient ((C.rowPieces main i).q ((C.atRow main r).label i))
      (C.rowFactors main r i) := by
  cases i with
  | inl a => exact C.rowIdem_preserves main r a
  | inr b => exact C.rowUnit_preserves main r b

set_option maxHeartbeats 820000 in
theorem rowProject_preserves :
    PreservesQuotient (C.atRow main r).columns.q (C.rowProject main r) := by
  let e := Diagonal.order (C.refined N.powerBase.K)
  let f := N.fourthExtension.trans e
  have ht := PreservesQuotient.product (C.rowPieces main) (C.atRow main r).label
    (C.rowFactors main r) (C.rowFactors_preserve main r)
  exact ht.along f.toLinearMap f.injective (C.rowProject main r) (C.rowProject_action main r)

def rowSplit : (C.atRow main r).columns.Split where
  projector := C.rowProject main r
  same := (C.rowProject_preserves main r).1
  zero := (C.rowProject_preserves main r).2

theorem rowSplit_block : (C.rowSplit main r).columns.block = C.rowProject main r :=
  (C.rowSplit main r).block

end GI.Vector.Affine.Frame.Chief

end
