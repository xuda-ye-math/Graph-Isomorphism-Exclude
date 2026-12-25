module

public import Isomorphism.LogSquared.FrameRAM.ColumnCells

@[expose] public section

/-! # Compute the shape and rank filter on the precise installed comparison schedule -/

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

variable (hl : Word Γ (fun i => (d i).sourceWord)) (hr : Word Γ (fun i => (d i).targetWord))
include hl hr

theorem Visible.dimensions :
    Sizes Γ (fun i => (d i).profile (presentation (d i).algebra (H i)))
      (fun i => slot (d i).algebra (H i) (j i)) :=
  sizes (M := M) (d := d) (P := fun i => presentation (d i).algebra (H i))
    (h.atSlot H a hj) hl hr

theorem Visible.pairTest {l : ∀ i, Index (reducedBasis (d i).algebra)}
    (hl' : Num Γ (fun i => (l i).val)) : Num Γ (fun i => bit
      (((d i).profile (presentation (d i).algebra (H i))).run
        (slot (d i).algebra (H i) (j i)) (slot (d i).algebra (H i) (l i)) = true)) :=
  (h.dimensions H a hj hl hr).run (h.dimensions H a hl' hl hr)

end Bands

end GI.LogSquared.FrameRAM
end
