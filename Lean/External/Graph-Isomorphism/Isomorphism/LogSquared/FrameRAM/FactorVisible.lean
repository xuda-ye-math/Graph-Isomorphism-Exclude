module

public import Isomorphism.LogSquared.FrameRAM.FactorEnd

@[expose] public section

/-! # Obtain both maps, the coefficient field and the size of each matrix block -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.Auxiliary.SingleExponential.Operators.LabelOrder
open GI.Auxiliary.Residue
open Blocks.Motion
namespace Splitting
open GI.LogSquared.Coordinates.Native.Corners GI.LogSquared.Coordinates.Native.TensorIndex
open GI.LogSquared.Wide.Wire.CoordinatePlay.CornerPlay
namespace Layout
variable {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {R : α → Type} [∀ i, Ring (R i)] [∀ i, Algebra (ZMod (p i)) (R i)]
    [∀ i, Finite (R i)] [∀ i, IsSemisimpleRing (R i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (R i)}
    (h : Nonunit.Visible Γ b) {j : ∀ i, Index (b i)} (hj : Num Γ (fun i => (j i).val))
    (L : ∀ i, Layout (b i))
include h hj

theorem endMap : Map Γ b b (fun i => ((L i).factor (j i)).endomorphism) := by
  simp only [end_eq]
  exact cutMap h hj

theorem embedding : Map Γ (fun i => (L i).basis (j i)) b
    (fun i => ((L i).factor (j i)).put) :=
  Factor.injection _ (endMap h hj L)

theorem projection : Map Γ b (fun i => (L i).basis (j i))
    (fun i => ((L i).factor (j i)).get.toLinearMap) :=
  Factor.projection _ (endMap h hj L)

theorem algebra : Nonunit.Visible Γ (fun i => (L i).basis (j i)) :=
  Factor.visible _ (endMap h hj L) h

theorem fieldTable : Nonunit.Visible Γ (fun i => (L i).fieldBasis (j i)) :=
  Scalars.visible (fun i => (L i).K (j i)) (algebra h hj L)

theorem degreeNum : Num Γ (fun i => (L i).degree (j i)) :=
  Natural.dimension (K := fun i => (L i).K (j i)) (V := fun i => (L i).Space (j i))
    (algebra h hj L)

end Layout
end Splitting

end GI.LogSquared.FrameRAM
end
