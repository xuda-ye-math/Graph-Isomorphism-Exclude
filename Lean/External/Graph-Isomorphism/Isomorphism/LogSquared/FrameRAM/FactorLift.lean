module

public import Isomorphism.LogSquared.FrameRAM.FactorDimensions

@[expose] public section

/-! # Lift each field-scaled matrix unit by one linear solve in the original algebra -/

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
variable {p n : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (ZMod p) A]
    [Finite A] (b : Basis (Fin n) (ZMod p) A)

attribute [local instance] finiteResidue
abbrev quotient := Ideal.Quotient.mkₐ (ZMod p) (Ring.jacobson A)

def lift (x : A ⧸ Ring.jacobson A) :=
  ((axes b).solve (axes (reducedBasis b)) (quotient (p := p) (A := A)).toLinearMap x).getD 0

omit [Finite A] in
theorem lift_eq (x : A ⧸ Ring.jacobson A) :
    (quotient (p := p) (A := A)) (lift b x) = x :=
  (axes b).solve_getD (axes (reducedBasis b))
    (quotient (p := p) (A := A)).toLinearMap x (Ideal.Quotient.mkₐ_surjective (ZMod p) (Ring.jacobson A) x)

def single (j : Index (reducedBasis b)) (r s : Fin ((plan b).degree j)) (a : (plan b).K j) :=
  lift b ((plan b).grid.symm (Blocks.Motion.cell (plan b).K (plan b).degree j r s a))

theorem single_eq (j : Index (reducedBasis b)) (r s : Fin ((plan b).degree j)) (a : (plan b).K j) :
    project (plan b).grid (single b j r s a) =
      Blocks.Motion.cell (plan b).K (plan b).degree j r s a :=
  (congrArg (plan b).grid (lift_eq b _)).trans ((plan b).grid.apply_symm_apply _)

end Reduction
end Splitting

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

include hj in
theorem readSingle (r s : ∀ i, Fin ((plan (b i)).degree (j i)))
    (hr : Num Γ (fun i => (r i).val)) (hs : Num Γ (fun i => (s i).val))
    (a : ∀ i, (plan (b i)).K (j i))
    (ha : Word Γ (fun i => vector ((plan (b i)).fieldBasis (j i)) (a i))) :
    Word Γ (fun i => vector (b i) (single (b i) (j i) (r i) (s i) (a i))) :=
  (Residue.map h).preimage _ (Layout.inverseCell (Residue.algebra h) hj
    (fun i => plan (b i)) r s hr hs a ha)

end Reduction
end Splitting

end GI.LogSquared.FrameRAM
end
