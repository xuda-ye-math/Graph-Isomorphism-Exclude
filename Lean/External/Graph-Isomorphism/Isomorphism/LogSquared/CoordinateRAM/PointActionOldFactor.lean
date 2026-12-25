module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionSquareTable

@[expose] public section

/-! # Read each retained factor inside its own moving algebra -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.LogSquared.Classical.Twist.Data GI.FiniteAlgebra Module
open GI.Vector.Coordinates.Decompose.Effective GI.Vector.Affine
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace SampleChart
open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.FiniteAlgebra.ExtensionRows
open scoped _root_.Classical
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))


variable (a : ∀ b, (y b).D.activeSlots)
    (ha : Spectral.At Γ (fun b => (y b).D.activeRows) a)

variable (hl : ∀ b, compress (y b).D (a b))

include h hi ha in
theorem oldFactor (k : Fin 4) :
    OldTape.Table Γ (fun b => (y b).D.scalarBasis) (fun b => SlotFrame.display (y b).D (a b))
      (fun b => Physical.oneFactor (y b).D (y b).covers (y b).main (i b) (a b) (hl b) k) := by
  let B : ∀ b, Finset (Fin (Physical.count (y b).D (a b) (hl b))) :=
    fun b => Physical.retained (y b).D (y b).covers (y b).main (i b) (a b) (hl b) k
  have vis : ChiefScan.Layers.VisibleSubset Γ B := @retainedVisible α Γ y h i hi a ha hl k
  have hk := fixedKernel (layers h) a ha h.degree hl B (@vis)
  let A := fun b => Physical.oneFactor (y b).D (y b).covers (y b).main (i b) (a b) (hl b) k
  have hp := h.data.projector (fun b => Physical.kernelRows (y b).D (a b) (hl b) (B b)) hk
  have ht := slotPull (layers h) a ha A (hp.congr fun b =>
    congrArg (Elimination.row (y b).N.coords.endomorphisms.tests)
      (Physical.retainedProjector (y b).D (y b).covers (y b).main (i b) (a b) (hl b) k).choose_spec.1.symm)
  let _ : ∀ b, Nontrivial ((y b).D.movingSpace (a b)) :=
    fun b => SlotFrame.positive (y b).D (a b)
  have r := CornerPlay.packed (slotRing (layers h) a ha) (slotDim (layers h) a ha)
    (slotSpace (layers h) a ha) (fun b => SlotFrame.column (y b).D (a b)) A ht
  exact r.congr fun b => TensorPlay.matrix_encoding (y b).D.scalarBasis
    (SlotFrame.display (y b).D (a b)) (Coordinates.fromBasis (SlotFrame.frame (y b).D (a b))) (A b)

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
