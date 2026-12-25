module

public import Isomorphism.LogSquared.FrameRAM.ShelfOutput

@[expose] public section

/-! # Solve the slice once the recursive stacks have been solved -/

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

open Coupling GI.LogSquared.Wide.Wire.CoordinatePlay
variable {F : ∀ i, ∀ q : Pair (G i), q.Reply}
    (s : PrefixRead.Service Γ (fun i => (v i).act) F)
    (hk : PermList Γ (fun i => (z i).reduced.map (v i).act))
    (hx : PermList Γ (fun i => (z i).scanned.map (v i).act))
include s hk hx

theorem slices (u : Node.Solved (Γ.bindFin fun i => (z i).requests.length)
    (fun t => ((z t.1).child ((z t.1).requests.get t.2) (v t.1)).node)) :
    ∃ r : ∀ i, Stack.Reply (Record.labels (M := M i)),
      Word Γ (fun i => Solvable.reply (v i).act (r i).answer) := by
  obtain ⟨a,w⟩ := h.ledger u
  let saved := fun i => Replay.receipts (((a i).data.map fun x =>
    Replay.wrap ((z i).name (v i) x.1) ++ Solvable.reply (v i).act x.2).map id)
  let Δ := Γ.adjoin saved
  have inc : Inclusion Γ Δ id := ⟨some,fun _ _ => rfl⟩
  refine ⟨fun i => (z i).sliceReply (a i) (F i),Word.letWord (f := saved) w ?_⟩
  exact (h.pull inc).output a (Word.input Δ none) (s.pull inc) (hk.weaken inc) (hx.weaken inc)

end ScanData
end Bands

end GI.LogSquared.FrameRAM
end
