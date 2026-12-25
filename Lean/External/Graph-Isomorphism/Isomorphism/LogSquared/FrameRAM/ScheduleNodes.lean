module

public import Isomorphism.LogSquared.FrameRAM.ScheduleList
public import Isomorphism.LogSquared.FrameRAM.ScheduleChild

@[expose] public section

/-! # Compute every recursive linear input in traversal order -/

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

theorem atEntries :
    Node.Data (Γ.bindFin fun i => (z i).requests.length)
      (fun t => ((z t.1).child ((z t.1).requests.get t.2) (v t.1)).node) := by
  have inc : Inclusion Γ (Γ.bindFin fun i => (z i).requests.length) Sigma.fst :=
    ⟨some,fun _ _ => rfl⟩
  exact (h.pull inc).node (fun t => (z t.1).requests.get t.2) h.requests.entries

end ScanData
end Bands

end GI.LogSquared.FrameRAM
end
