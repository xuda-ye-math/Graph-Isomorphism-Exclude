module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Diagonal.Matrix
public import GIReduce.Algebra.Finite.SplitColumns

@[expose] public section

/-!
# A quotient basis determined by the ordered ambient projectors

The family is defined over the scalar extension of the fourth power.
Pull its sections back to the original fourth power by the canonical
same-field equivalence. The resulting columns depend only on the
computed product of the diagonal units.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.Vector.Coordinates GI.FiniteAlgebra Decompose.Effective
open Join.Quartic

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0,0} p P d} [Nontrivial N.V] (C : N.Chief)

abbrev indexedFamily :=
  (scheme (π := C.activePerm) (C.refined N.powerBase.K) C.indexedLines).family

abbrev indexedLabel : Fin C.lineRows.length ≃ C.indexedFamily.I :=
  labelOrder (π := C.activePerm) (C.refined N.powerBase.K)
    C.indexedLines C.lineKeys C.lineSlots C.lineSlots_spec

abbrev cuts := sections (π := C.activePerm) (C.refined N.powerBase.K) C.indexedLines

def columns (j : C.indexedFamily.I) :
    SplitColumns N.powerBase.K N.Fourth (C.indexedFamily.W j) (Four N.ambientIndex) where
  basis := N.ambientFourthBasis
  order := N.fourthRows
  full := N.fourthRows_spec.full
  q := (C.indexedFamily.q j).comp N.fourthExtension.toLinearMap
  inc := N.fourthExtension.symm.toLinearMap.comp (C.cuts.inc j)
  same w := by
    change C.indexedFamily.q j (N.fourthExtension (N.fourthExtension.symm (C.cuts.inc j w))) = w
    rw [LinearEquiv.apply_symm_apply]
    exact C.cuts.same j w

theorem block_diagonal (r : Fin C.lineRows.length) :
    (C.columns (C.indexedLabel r)).block = C.diagonal r := by
  apply LinearMap.ext
  intro v
  apply N.fourthExtension.injective
  change N.fourthExtension (N.fourthExtension.symm
    (C.projector C.indexedLines C.lineSlots C.lineSlots_spec C.lineKeys r
      (N.fourthExtension v))) = _
  rw [LinearEquiv.apply_symm_apply,N.fourthExtension_apply,
    N.fourthExtension_apply,C.diagonal_extend]

def columnBases : C.indexedFamily.LabelBases := fun j =>
  ⟨(C.columns j).size,(C.columns j).quotientBasis⟩

end GI.Vector.Affine.Frame.Chief
