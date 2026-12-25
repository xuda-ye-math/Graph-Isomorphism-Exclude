module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionStepLink

@[expose] public section

/-! # Single-block coefficient queries in the two native charts -/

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

open GI.RAM.First.Quartic.OrbitScan GI.Vector.Coordinates PositionTape

def ReadAt (Γ : Formula.Context α) (y : α → ChiefJob)
    (i : ∀ b, Index (y b)) (a : ∀ b, Block (y b) (i b)) : Prop :=
  Spectral.At Γ (fun b => (y b).D.activeRows) (fun b => baseSlot (y b) (i b) (a b)) →
  ∀ k : ∀ b, Fin (cellCount (y b) (i b) (a b)), Num Γ (fun b => (k b).val) →
    ∀ r : ∀ b, Fin (cellWidth (y b) (i b) (a b)), Num Γ (fun b => (r b).val) →
    ∀ s : ∀ b, Fin (cellWidth (y b) (i b) (a b)), Num Γ (fun b => (s b).val) →
    TensorPlay.Scalar Γ (fun b => (y b).D.scalarBasis)
      (fun b => cellAt (y b) (i b) (a b) (k b) (r b) (s b))

abbrev ShardAt (y : ChiefJob) (i : Index y) := (frame y i).R.Light
abbrev WholeAt (y : ChiefJob) := Native.Whole y.D y.covers y.main (orbits y.D)

def ShardCells : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    ∀ a : ∀ b, ShardAt (y b) (i b), ReadAt Γ y i (fun b => .inl (a b))

def WholeCells : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    ∀ a : ∀ b, WholeAt (y b), ReadAt Γ y i (fun b => .inr (a b))

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
