module

public import Isomorphism.LogSquared.FrameRAM.ScheduleTable
public import Isomorphism.LogSquared.FrameRAM.ScheduleStore

@[expose] public section

/-! # Build the encoded block archive from the recursive solver on all visits -/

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

theorem ledger (u : Node.Solved (Γ.bindFin fun i => (z i).requests.length)
    (fun t => ((z t.1).child ((z t.1).requests.get t.2) (v t.1)).node)) :
    ∃ a : ∀ i, (z i).Ledger,
      Archive.Visible Γ (fun i w => Replay.wrap ((z i).name (v i) w.1) ++
        Solvable.reply (v i).act w.2) (fun i => (a i).data) := by
  have inc : Inclusion Γ (Γ.bindFin fun i => (z i).requests.length) Sigma.fst :=
    ⟨some,fun _ _ => rfl⟩
  refine Schedule.collect (fun i => (z i).send) (fun i => (z i).requests)
    (fun i => (z i).name (v i)) (fun i => Solvable.reply (v i).act) h.requests ?_
  exact (h.pull inc).outcome
    (fun t => (z t.1).requests.get t.2) h.requests.entries u

end ScanData
end Bands

end GI.LogSquared.FrameRAM
end
