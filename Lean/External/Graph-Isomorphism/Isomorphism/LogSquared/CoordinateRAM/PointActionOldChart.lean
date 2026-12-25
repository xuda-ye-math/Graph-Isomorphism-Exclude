module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionOldBlock
public import Isomorphism.LogSquared.CoordinateRAM.PointActionSectionTable

@[expose] public section

/-! # Compute the old quotient width and all lifted matrix units in local coordinates -/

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


include h hi ha

theorem oldSize :
    Num Γ (fun b => (localColumns (y b) (i b) (a b)).size) := by
  have v := h.data.scalarBasis (fun b => (y b).D)
  exact (GI.RAM.Quartic.Columns.quotient (fun b => localColumns (y b) (i b) (a b))
    v (oldLength h a ha) (oldBlock h i hi a ha)).size

theorem oldTable (j k : ∀ b, Fin (localColumns (y b) (i b) (a b)).size)
    (hj : Num Γ (fun b => (j b).val)) (hk : Num Γ (fun b => (k b).val)) :
    OldTape.Table Γ (fun b => (y b).D.scalarBasis)
      (fun b => SlotFrame.tensorBasis (y b).D (a b))
      (fun b => OldTape.liftUnit (localColumns (y b) (i b) (a b)) (j b) (k b)) :=
  OldTape.liftTable (fun b => localColumns (y b) (i b) (a b))
    (h.data.scalarBasis (fun b => (y b).D)) (oldLength h a ha) (oldBlock h i hi a ha)
    j k hj hk

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
