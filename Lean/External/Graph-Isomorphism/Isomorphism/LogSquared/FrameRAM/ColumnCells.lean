module

public import Isomorphism.LogSquared.FrameRAM.ColumnField

@[expose] public section

/-! # Give the installed site the same readable scaled units as the algebra scan -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open Blocks Blocks.Motion Blocks.Sections
namespace Bands
variable {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {A G : α → Type} [∀ i, Ring (A i)] [∀ i, Group (G i)]
    [∀ i, Algebra (ZMod (p i)) (A i)] {M : ∀ i, Layer (A i) (ZMod (p i)) (G i)}
    {d : ∀ i, Data (M i)}

open GI.LogSquared.FrameRAM.Splitting Splitting.Reduction
attribute [local instance] finiteResidue Multiplicity.via Multiplicity.tower
variable [∀ i, Finite (A i)] {N : ∀ i, Subgroup (G i)} [∀ i, (N i).Normal]
    (H : ∀ i, Motion.Law (M i).action.twist (N i))
    (h : Visible Γ d)
    (a : Nonunit.Visible Γ (fun i => (d i).algebra))
    {j : ∀ i, Index (reducedBasis (d i).algebra)} (hj : Num Γ (fun i => (j i).val))
include h a hj

theorem Visible.atSlot :
    Multiplicity.Cells Γ (Z := fun i => Motion.band (M i))
      (fun i => (presentation (d i).algebra (H i)).D.K)
      (fun i => (presentation (d i).algebra (H i)).d)
      (fun i => (d i).basis) (fun i => slot (d i).algebra (H i) (j i))
      (fun i => Reduction.scalars (d i).algebra (H i) (j i)) := by
  dsimp +instances only [presentation,slot,Motion.FieldAction.install,Reduction.scalars,Multiplicity.via]
  exact h.cells a hj

end Bands

end GI.LogSquared.FrameRAM
end
