module

public import Isomorphism.LogSquared.FrameRAM.FactorCell

@[expose] public section

/-! # Recover a scalar matrix cell of any normalized simple factor in the quotient algebra -/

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

theorem inverseCell (r s : ∀ i, Fin ((L i).degree (j i)))
    (hr : Num Γ (fun i => (r i).val)) (hs : Num Γ (fun i => (s i).val))
    (a : ∀ i, (L i).K (j i)) (ha : Word Γ (fun i => vector ((L i).fieldBasis (j i)) (a i))) :
    Word Γ (fun i => vector (b i) ((L i).grid.symm
      (Blocks.Motion.cell (L i).K (L i).degree (j i) (r i) (s i) (a i)))) := by
  have d := algebra h hj L
  have hu := Natural.unit (K := fun i => (L i).K (j i)) (V := fun i => (L i).Space (j i))
    d r s hr hs
  have f := Scalars.space (fun i => (L i).K (j i)) d
  have z := f.act (e := fun i => i) (Δ := Γ) ⟨id,fun _ _ => rfl⟩ a
    (fun i => axisUnit (Natural.standard ((L i).basis (j i))) (r i) (s i)) ha hu
  apply ((embedding h hj L).apply _ z).congr
  intro i
  exact congrArg (vector (b i)) ((L i).grid.symm_apply_eq.mpr
    ((L i).grid_scaled (j i) (r i) (s i) (a i)).symm).symm

end Layout
end Splitting

end GI.LogSquared.FrameRAM
end
