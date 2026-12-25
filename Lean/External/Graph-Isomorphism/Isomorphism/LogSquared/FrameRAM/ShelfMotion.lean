module

public import Isomorphism.LogSquared.FrameRAM.ShelfDimensions
public import Isomorphism.LogSquared.FrameRAM.ShelfFactor

@[expose] public section

/-! # Compute the factor position moved by a displayed lift -/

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

variable (g : ∀ i, G i ⧸ N i) (r : ∀ i, Fin ((z i).d.stage (z i).H).n)
    (hg : Scan.Table Γ (fun i => (v i).act ((z i).read (g i))))
    (hr : Num Γ (fun i => (r i).val))
include hg

theorem across (m : α → ℕ) (y : ∀ t : Σ i, Fin (m i), A t.1)
    (hy : Word (Γ.bindFin m) (fun t => vector (z t.1).d.algebra (y t))) :
    Word (Γ.bindFin m) (fun t => vector (z t.1).d.algebra
      ((M t.1).action.twist ((z t.1).read (g t.1)) (y t))) :=
  h.access.twist (Δ := Γ.bindFin m) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
    (fun t => (z t.1).read (g t.1)) (hg.liftFin m) y hy

include hr in
theorem actionIndex : Num Γ (fun i => (((z i).d.stage (z i).H).D.W.act (r i) (g i)).val) := by
  have c : Inclusion Γ Γ id := ⟨id,fun _ _ => rfl⟩
  let w := fun i => (z i).read (g i)
  apply (Reduction.permutation h.access.algebra (j := fun i => (z i).unplace (r i))
    (hr.congr fun i => Record.index_read (z := z) i (r i))
    (fun i => (z i).H) w (h.access.twist c w hg)).congr
  intro i
  dsimp only [w]
  rw [Record.liftedAction]

end ScanData
end Bands

end GI.LogSquared.FrameRAM
end
