module

public import Isomorphism.LogSquared.FrameRAM.FactorDegree

@[expose] public section

/-! # No hidden column is needed to read a normalized matrix entry or a matrix unit -/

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

namespace Natural
variable {p n : ℕ} [Fact p.Prime] {K V : Type} [Field K] [Algebra (ZMod p) K]
    [AddCommGroup V] [Module K V] [Module (ZMod p) V] [IsScalarTower (ZMod p) K V]
    [FiniteDimensional K V] [Nontrivial V]
    (b : Basis (Fin n) (ZMod p) (End K V))

def column : (Slice.primitive (axes b)).Column :=
  let hv := exists_ne (0 : (Slice.primitive (axes b)).U)
  ⟨hv.choose,hv.choose_spec,Slice.primitive_rank _⟩

abbrev standard := (column b).orderedBasis (axes b)
abbrev display := LinearMap.toMatrixAlgEquiv (standard b)

end Natural
end Splitting

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.Auxiliary.SingleExponential.Operators.LabelOrder
open GI.Auxiliary.Residue
open Blocks.Motion
namespace Splitting

namespace Natural
variable {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {K V : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    [∀ i, Module (ZMod (p i)) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    [∀ i, FiniteDimensional (K i) (V i)] [∀ i, Nontrivial (V i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (End (K i) (V i))}
    (h : Nonunit.Visible Γ b)
open GI.LogSquared.Coordinates.Native.Corners GI.LogSquared.Coordinates.Native.TensorIndex
open GI.LogSquared.Wide.Wire.CoordinatePlay.CornerPlay
include h

variable (r s : ∀ i, Fin (finrank (K i) (V i)))
    (hr : Num Γ (fun i => (r i).val)) (hs : Num Γ (fun i => (s i).val))
include hr hs

theorem unit : Word Γ (fun i => vector (b i) (axisUnit (standard (b i)) (r i) (s i))) :=
  readUnit h (dimension h) (Scalars.space K h) (fun i => column (b i)) r s hr hs

theorem read (x : ∀ i, End (K i) (V i)) (hx : Word Γ (fun i => vector (b i) (x i))) :
    Word Γ (fun i => vector (Scalars.basis (K i) (b i)) (display (b i) (x i) (r i) (s i))) :=
  entry h (dimension h) (Scalars.space K h) (fun i => column (b i)) x hx r s hr hs

end Natural
end Splitting

end GI.LogSquared.FrameRAM
end
