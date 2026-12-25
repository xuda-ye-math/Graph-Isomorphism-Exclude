module

public import Isomorphism.LogSquared.CoordinateRAM.RetainedFactor

@[expose] public section

/-! # Tensor the four displayed matrices in the order of the physical row -/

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

theorem compressedBlocks : ReadsCompressedBlocks := by
  intro α Γ y h i hi a ha hl
  refine ⟨fun b => Physical.retainedBlock (y b).D (y b).covers (y b).main (i b) (a b) (hl b),
    fun b => Physical.retained_preserves _ _ _ _ _ (hl b),?_⟩
  have f := h.data.scalarBasis (fun b => (y b).D)
  have n := h.data.ambientLength (fun b => (y b).D)
  have n₂ := Spectral.productLength n n
  have known := retainedFactor h i hi a ha hl
  have left := Spectral.Table.tensor f n n (known 0) (known 1)
  have right := Spectral.Table.tensor f n n (known 2) (known 3)
  apply Word.congr (Spectral.Table.tensor f n₂ n₂ left right)
  intro b
  exact congrArg (Spectral.encode (y b).D.scalarBasis (y b).N.fourthRows)
    (Physical.retained_matrix (y b).D (y b).covers (y b).main (i b) (a b) (hl b)).symm

theorem render_extra (lines : ReadsLines) (extra : ReadsLineBlocks) : Renders :=
  render_blocks lines compressedBlocks extra

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
