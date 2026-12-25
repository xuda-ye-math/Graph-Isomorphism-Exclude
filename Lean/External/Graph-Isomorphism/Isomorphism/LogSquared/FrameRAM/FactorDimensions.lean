module

public import Isomorphism.LogSquared.FrameRAM.FactorResidue

@[expose] public section

/-! # Read the number of components, each matrix degree and its center on the original algebra -/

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

theorem count : Num Γ (fun i => (values (reducedBasis (b i))).length) :=
  size (Residue.algebra h)

include hj

theorem degrees : Num Γ (fun i => (plan (b i)).degree (j i)) :=
  Layout.degreeNum (Residue.algebra h) hj (fun i => plan (b i))

theorem fields : Nonunit.Visible Γ (fun i => (plan (b i)).fieldBasis (j i)) :=
  Layout.fieldTable (Residue.algebra h) hj (fun i => plan (b i))

variable (r s : ∀ i, Fin ((plan (b i)).degree (j i)))
    (hr : Num Γ (fun i => (r i).val)) (hs : Num Γ (fun i => (s i).val))
include hr hs

theorem entry (x : ∀ i, A i) (hx : Word Γ (fun i => vector (b i) (x i))) :
    Word Γ (fun i => vector ((plan (b i)).fieldBasis (j i))
      (Blocks.Motion.project (plan (b i)).grid (x i) (j i) (r i) (s i))) :=
  Layout.readEntry (Residue.algebra h) hj (fun i => plan (b i)) r s hr hs _
    ((Residue.map h).apply x hx)

end Reduction
end Splitting

end GI.LogSquared.FrameRAM
end
