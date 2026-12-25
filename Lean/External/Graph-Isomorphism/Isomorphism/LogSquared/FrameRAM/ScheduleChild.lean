module

public import Isomorphism.LogSquared.FrameRAM.ScheduleScan
public import Isomorphism.LogSquared.FrameRAM.LockContract

@[expose] public section

/-! # Recover a recursive input from any displayed key -/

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

theorem node (q : ∀ i, (z i).Key) (hw : Word Γ (fun i => (z i).name (v i) (q i))) :
    Node.Data Γ (fun i => ((z i).child (q i) (v i)).node) := by
  have a := Schedule.parts (v := fun i g => (v i).act ((z i).read g))
    (t := fun i => (q i).val) hw
  exact h.access.child (z := z) q a.1 a.2.2
    (h.seeds (Δ := Γ) (e := id) ⟨id,fun _ _ => rfl⟩ (fun i => (z i).source (q i)) a.1)

end ScanData
end Bands

end GI.LogSquared.FrameRAM
end
