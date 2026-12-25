module

public import Isomorphism.LogSquared.FrameRAM.AdjustRequest
public import Isomorphism.LogSquared.FrameRAM.GradeMatrices
public import Isomorphism.LogSquared.FrameRAM.FactorArrow

@[expose] public section

/-! # Test an entry in a projected factor against zero -/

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

namespace Reduction
attribute [local instance] finiteResidue
variable {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {A : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)] [∀ i, Finite (A i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)}
    (h : Nonunit.Visible Γ b) {j : ∀ i, Index (reducedBasis (b i))} (hj : Num Γ (fun i => (j i).val))
include h

include hj

theorem cellZero (r s : ∀ i, Fin ((plan (b i)).degree (j i)))
    (hr : Num Γ (fun i => (r i).val)) (hs : Num Γ (fun i => (s i).val))
    (x : ∀ i, A i) (hx : Word Γ (fun i => vector (b i) (x i))) :
    Num Γ (fun i => bit (project (plan (b i)).grid (x i) (j i) (r i) (s i) = 0)) :=
  Inspect.equal (fun i => axes ((plan (b i)).fieldBasis (j i)))
    (fun i => project (plan (b i)).grid (x i) (j i) (r i) (s i))
    (fun _ => 0) (entry h hj r s hr hs x hx) (fields h hj).zero

end Reduction
end Splitting

end GI.LogSquared.FrameRAM
end
