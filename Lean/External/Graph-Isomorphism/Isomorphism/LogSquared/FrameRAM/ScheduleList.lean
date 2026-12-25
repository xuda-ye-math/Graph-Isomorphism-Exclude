module

public import Isomorphism.LogSquared.FrameRAM.SchedulePair
public import Isomorphism.LogSquared.FrameRAM.SchedulePull

@[expose] public section

/-! # Read the precise nested traversal of the installed grade -/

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

theorem requests : Archive.Visible Γ (fun i => (z i).name (v i)) (fun i => (z i).requests) := by
  let P := fun i => (z i).d.stage (z i).H
  let _ : ∀ i r t, DecidableEq (Iso (P i).D r t) := fun _ _ _ => Classical.typeDecidableEq _
  let rows := fun i => Sections.Scan.values (N i) (z i).check (z i).ok (z i).s (z i).cap
  let f := fun i g => (v i).act ((z i).read g)
  refine Schedule.keys (fun i => (P i).D) rows (fun i => (z i).d.profile (P i)) f h.size ?_
  intro β Δ e inc r t hr ht
  have a := h.pull inc
  exact Schedule.lineIf (fun i => f (e i)) r t hr ht a.access.degree
    (fun i => (z (e i)).row (r i) (t i)) (a.rowList r t hr ht)
    (fun i => ((z (e i)).d.profile (P (e i))).run (r i) (t i))
    (a.pairTest r t hr ht)

end ScanData
end Bands

end GI.LogSquared.FrameRAM
end
