module

public import Isomorphism.LogSquared.FrameRAM.AdjustSlot

@[expose] public section

/-! # Access width, diagonal lift and grid in the installed presentation -/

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
    {σ : ∀ i, G i → A i ≃+* A i} (H : ∀ i, Law (σ i) (N i))
include hj

theorem readWidth : Num Γ (fun i => (presentation (b i) (H i)).d (slot (b i) (H i) (j i))) := by
  dsimp +instances only [presentation,FieldAction.install,slot]
  exact degrees h hj

theorem readLift : Word Γ (fun i => vector (b i) (diagonal (b i) (j i))) :=
  readSingle h hj (fun i => pivot (b i) (j i)) (fun i => pivot (b i) (j i))
    (Num.const Γ 0) (Num.const Γ 0) (fun _ => 1) (fields h hj).one

end Reduction
end Splitting

end GI.LogSquared.FrameRAM
end
