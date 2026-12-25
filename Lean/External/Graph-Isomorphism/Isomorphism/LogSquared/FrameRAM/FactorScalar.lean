module

public import Isomorphism.LogSquared.FrameRAM.FactorPrimes

@[expose] public section

/-! # Compute a scalar on one factor and zero on the others -/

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
namespace Layout
variable {p n : ℕ} [Fact p.Prime] {R : Type} [Ring R] [Algebra (ZMod p) R]
    [Finite R] [IsSemisimpleRing R] {b : Basis (Fin n) (ZMod p) R}
    (L : Layout b) (j : Index b)

abbrev diagonal (c : L.K j) := (L.factor j).put (algebraMap (L.K j) (L.Ops j) c)

theorem grid_diagonal (c : L.K j) :
    L.grid (L.diagonal j c) = Pi.single j (Matrix.scalar _ c) := by
  funext i
  by_cases e : i = j
  · subst i
    rw [grid_entry,diagonal,(L.factor j).back _,Pi.single_eq_same,AlgEquiv.commutes]
    rfl
  · let v := (L.conversion j).symm (algebraMap (L.K j) (L.Ops j) c)
    change L.normalize i (L.chart (L.chart.symm (Pi.single j v)) i) = _
    rw [AlgEquiv.apply_symm_apply,Pi.single_eq_of_ne e,map_zero,Pi.single_eq_of_ne e]

theorem grid_tag : L.grid (tag b j) = Pi.single j 1 := by
  funext i
  change L.normalize i (L.chart (tag b j) i) = _
  rw [L.tags]
  by_cases e : i = j
  · subst i
    rw [Pi.single_eq_same,map_one,Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne e,map_zero,Pi.single_eq_of_ne e]

end Layout
end Splitting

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

theorem readDiagonal (c : ∀ i, (L i).K (j i))
    (hc : Word Γ (fun i => vector ((L i).fieldBasis (j i)) (c i))) :
    Word Γ (fun i => vector (b i) ((L i).diagonal (j i) (c i))) :=
  (embedding h hj L).apply _ ((Scalars.embed (fun i => (L i).K (j i)) (algebra h hj L)).apply c hc)

end Layout
end Splitting

end GI.LogSquared.FrameRAM
end
