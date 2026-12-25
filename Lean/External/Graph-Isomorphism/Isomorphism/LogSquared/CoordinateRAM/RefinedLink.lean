module

public import Isomorphism.LogSquared.CoordinateRAM.RefinedActive

@[expose] public section

/-! # The two ordered products supply the quotient chart and scalar observations -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Position.Batches GI.Vector.Source
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule


open GI.RAM.First.Quartic.Inflation.Affine GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical

set_option maxHeartbeats 650000 in
theorem fromLocal (read : ReadsLocalBlocks) : ReadsProjectors := by
  intro α Γ y h i hi
  obtain ⟨A,hA,act⟩ := activeProduct h i hi read
  let s := fun b => Physical.displaySplit (y b).D (y b).covers (y b).main (i b) (A b) (hA b)
  refine ⟨s,?_⟩
  have w := layers h
  apply Word.congr (Spectral.Table.mul (h.data.scalarBasis (fun b => (y b).D))
    w.fourthLength (fun b => (y b).N.fourthRows_spec) act (spectralProduct h i hi))
  intro b
  apply congrArg (Spectral.encode (y b).D.scalarBasis (y b).N.fourthRows)
  exact (Physical.projector_matrix (y b).D (y b).covers (y b).main (i b) (A b)).symm.trans
    (congrArg (LinearMap.toMatrixAlgEquiv (y b).N.ambientFourthBasis) (s b).block.symm)

theorem render_local (lines : ReadsLines) (read : ReadsLocalBlocks) : Renders :=
  render_projected lines (fromLocal read)

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
