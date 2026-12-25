module

public import Isomorphism.LogSquared.FrameRAM.ScheduleBand
public import Isomorphism.LogSquared.FrameRAM.ColumnInstalled
public import Isomorphism.LogSquared.FrameRAM.LockAccess

@[expose] public section

/-! # Read lists of ticket representatives and the computed lock generators -/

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

structure ScanData (Γ : Formula.Context α) (z : ∀ i, Record (M i) (N i) (b i))
    (v : ∀ i, Stacks.Host (G i)) : Prop where
  access : Access Γ (fun i => (z i).d) v
  list : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ r t : ∀ i, (z (e i)).indices, Num Δ (fun i => (r i).val) → Num Δ (fun i => (t i).val) →
    PermList Δ (fun i => ((z (e i)).chosen (r i) (t i)).map (v (e i)).act)
  seeds : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ r : ∀ i, (z (e i)).indices, Num Δ (fun i => (r i).val) →
    PermList Δ (fun i =>
      ((z (e i)).seeds (r i)).entries.map (fun g => (v (e i)).act g.val))

namespace ScanData
variable (h : ScanData Γ z v)
include h
theorem size : Num Γ (fun i => ((z i).d.stage (z i).H).n) := by
  dsimp +instances only [Data.stage, presentation, FieldAction.install]
  exact Reduction.count h.access.algebra

end ScanData
end Bands

end GI.LogSquared.FrameRAM
end
