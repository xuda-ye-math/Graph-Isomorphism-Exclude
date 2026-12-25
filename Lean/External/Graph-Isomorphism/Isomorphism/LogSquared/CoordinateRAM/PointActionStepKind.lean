module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepRegions

@[expose] public section

/-! # Identify the block sort using the existing compression bit -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical


open GI.FiniteAlgebra GI.Vector.Affine PointBoard
open GI.FiniteAlgebra.ExtensionRows
open scoped TensorProduct
namespace JobTape

open GI.Vector.Coordinates
variable (y : ChiefJob) (i : Index y) (x : Block y i)

theorem shardOf (h : compress y.D (baseSlot y i x)) :
    ∃ z : ShardAt y i, x = Sum.inl z := by
  cases x with
  | inl z => exact ⟨z,rfl⟩
  | inr z => exact (z.property.1 h).elim

theorem wholeOf (h : ¬compress y.D (baseSlot y i x)) :
    ∃ z : WholeAt y, x = Sum.inr z := by
  cases x with
  | inl z => exact (h z.property).elim
  | inr z => exact ⟨z,rfl⟩

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
