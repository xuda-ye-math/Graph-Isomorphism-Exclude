module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Rows.Split
public import GIReduce.LogSquared.Coordinates.JoinedColumns
public import GIReduce.LogSquared.Coordinates.NativeMotion
public import GIReduce.LogSquared.Coordinates.SpectralTest

@[expose] public section

/-! # Local projector requirements for the joined label -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Affine GI.LogSquared.Models
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] [DecidableEq P] (C : N.Chief)

open GI.Vector.Coordinates GI.Vector.Affine.Frame GI.FiniteAlgebra Module
open FourthPower Decompose Decompose.Effective
open scoped _root_.Classical

namespace Physical
variable (c : CoverFacts) (main : GI.CFSG) (r : Physical.Row C c main)

abbrev ActiveEnd (i : C.activeSlots) :=
  End N.powerBase.K (Space N.powerBase.K (C.movingSpace i))

abbrev mixedPieces (i : C.activeSlots ⊕ C.otherSlots) :
    Pieces N.powerBase.K (Space N.powerBase.K (Fin (C.refinement.dim i) → N.powerBase.K)) :=
  (finalScheme C c main).pieces i

def preservesAt (i : C.activeSlots) (T : ActiveEnd C i) :=
  PreservesQuotient ((mixedPieces C c main (.inl i)).q (label C c main r (.inl i))) T

theorem spectral_preserves (b : C.otherSlots) :
    PreservesQuotient ((mixedPieces C c main (.inr b)).q (label C c main r (.inr b)))
      (C.localUnit b (spectral C c main r b)) :=
  PreservesQuotient.unit (C.indexedLines b).b (C.lineKeys b (spectral C c main r b))

variable (A : ∀ i, ActiveEnd C i)

def factors : ∀ i : C.activeSlots ⊕ C.otherSlots,
    End N.powerBase.K (Space N.powerBase.K (Fin (C.refinement.dim i) → N.powerBase.K))
  | .inl i => A i
  | .inr b => C.localUnit b (spectral C c main r b)

theorem preserves_factors (h : ∀ i, preservesAt C c main r i (A i))
    (i : C.activeSlots ⊕ C.otherSlots) :
    PreservesQuotient ((mixedPieces C c main i).q (label C c main r i))
      (factors C c main r A i) := by
  cases i with
  | inl a => exact h a
  | inr b => exact spectral_preserves C c main r b

end Physical

end GI.LogSquared.Coordinates.Native
end
