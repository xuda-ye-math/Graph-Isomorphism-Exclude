module

public import Isomorphism.LogSquared.FrameRAM.FactorChart

@[expose] public section

/-! # Evaluate normalized matrix entries and recover the elementary units in ambient coordinates -/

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

variable (r s : ∀ i, Fin ((L i).degree (j i))) (hr : Num Γ (fun i => (r i).val))
    (hs : Num Γ (fun i => (s i).val))
include hr hs

theorem readUnit : Word Γ (fun i => vector (b i) ((L i).unit (j i) (r i) (s i))) :=
  (embedding h hj L).apply _ (Natural.unit
    (K := fun i => (L i).K (j i)) (V := fun i => (L i).Space (j i))
    (algebra h hj L) r s hr hs)

theorem readEntry (x : ∀ i, R i) (hx : Word Γ (fun i => vector (b i) (x i))) :
    Word Γ (fun i => vector ((L i).fieldBasis (j i))
      ((L i).grid (x i) (j i) (r i) (s i))) :=
  Natural.read (K := fun i => (L i).K (j i)) (V := fun i => (L i).Space (j i))
    (algebra h hj L) r s hr hs _ ((projection h hj L).apply x hx)

end Layout
end Splitting

end GI.LogSquared.FrameRAM
end
