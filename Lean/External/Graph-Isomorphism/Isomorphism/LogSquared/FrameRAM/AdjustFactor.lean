module

public import Isomorphism.LogSquared.FrameRAM.AdjustMaskRead

@[expose] public section

/-! # Select the correction column in any band over the ordered factors -/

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

variable {G : α → Type} [∀ i, Group (G i)] {N : ∀ i, Subgroup (G i)} [∀ i, (N i).Normal]
    {Z : α → Type} [∀ i, AddCommGroup (Z i)] [∀ i, Module (A i) (Z i)]
    [∀ i, Module (ZMod (p i)) (Z i)]
    {U : ∀ i, Blocks.Sections.Cover (A i) (ZMod (p i)) (G i) (Z i)}
    (H : ∀ i, Law (U i).twist (N i))
    (R : ∀ i, ArrayChart (U i) (presentation (b i) (H i)))
    (a : ∀ i, (presentation (b i) (H i)).localGroup (slot (b i) (H i) (j i)))
    (twist : ∀ v : ∀ i, A i, Word Γ (fun i => vector (b i) (v i)) →
      Word Γ (fun i => vector (b i) ((U i).twist (a i).val (v i))))
include hj twist

theorem readColumn : Num Γ (fun i =>
    (Adjust.column ((R i).twisted (slot (b i) (H i) (j i))) 0 (a i)).val) :=
  Adjust.select (U := U) (P := fun i => presentation (b i) (H i))
    R (fun i => slot (b i) (H i) (j i)) a (fun _ => 0)
    (fun i => diagonal (b i) (j i)) (fun i => diagonal_eq (b i) (H i) (j i))
    (readWidth h hj H)
    (readGrid h hj H (fun i => (U i).twist (a i).val (diagonal (b i) (j i)))
      (twist _ (readLift h hj)))

end Reduction
end Splitting

end GI.LogSquared.FrameRAM
end
