module

public import Isomorphism.LogSquared.FrameRAM.ShelfActual

@[expose] public section

/-! # Read the sizes of the original positions passed to the test -/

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
    [∀ i, Finite (G i)] {b : α → ℕ} {z : ∀ i, Record (M i) (N i) (b i)}
    {v : ∀ i, Stacks.Host (G i)}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace ScanData
variable (h : ScanData Γ z v)
include h

theorem atPosition (r : ∀ i, Fin ((z i).d.stage (z i).H).n)
    (hr : Num Γ (fun i => (r i).val)) :
    Sizes Γ (fun i => (z i).d.profile ((z i).d.stage (z i).H)) r := by
  have a := h.access.band.dimensions (fun i => (z i).H) h.access.algebra
    (j := fun i => (z i).unplace (r i)) (hr.congr fun i => Record.index_read (z := z) i (r i))
    h.access.source h.access.target
  dsimp +instances only [Data.stage, Record.unplace, slot, presentation, FieldAction.install] at a ⊢
  exact a

end ScanData
end Bands

end GI.LogSquared.FrameRAM
end
