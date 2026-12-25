module

public import Isomorphism.LogSquared.FrameRAM.ShelfResult

@[expose] public section

/-! # All traversal inputs before the recursive calls -/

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


structure Prepared (Γ : Formula.Context α) (z : ∀ i, Record (M i) (N i) (b i))
    (v : ∀ i, Stacks.Host (G i)) : Prop extends ScanData Γ z v where
  kernel : PermList Γ (fun i => (z i).reduced.map (v i).act)
  transversal : PermList Γ (fun i => (z i).scanned.map (v i).act)

open Coupling GI.LogSquared.Wide.Wire.CoordinatePlay

theorem Prepared.slices (h : Prepared Γ z v) {F : ∀ i, ∀ q : Pair (G i), q.Reply}
    (s : PrefixRead.Service Γ (fun i => (v i).act) F)
    (u : Node.Solved (Γ.bindFin fun i => (z i).requests.length)
      (fun t => ((z t.1).child ((z t.1).requests.get t.2) (v t.1)).node)) :
    ∃ r : ∀ i, Stack.Reply (Record.labels (M := M i)),
      Word Γ (fun i => Solvable.reply (v i).act (r i).answer) :=
  h.toScanData.slices s h.kernel h.transversal u

end Bands

end GI.LogSquared.FrameRAM
end
