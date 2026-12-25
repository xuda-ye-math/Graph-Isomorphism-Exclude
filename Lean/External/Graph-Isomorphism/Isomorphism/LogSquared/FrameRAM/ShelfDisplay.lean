module

public import Isomorphism.LogSquared.FrameRAM.ShelfArrows

@[expose] public section

/-! # Every lookup operation is executable from the archive and the original band access -/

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

variable (a : ∀ i, (z i).Ledger)
    (w : Archive.Visible Γ (fun i x => Replay.wrap ((z i).name (v i) x.1) ++
      Solvable.reply (v i).act x.2) (fun i => (a i).data))
include w

set_option maxHeartbeats 425000 in
theorem display : Shelf.View Γ (fun i => (z i).book (v i) (a i)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · dsimp only [Record.book]
    exact h.size
  · dsimp only [Record.book,Shelf.Book.code,Record.entries,Shelf.Book.perm,Shelf.Book.reply]
    refine Archive.Records.congr w ?_
    intro i
    simp only [List.map_map, Function.comp_def, Record.name, Record.read, Shelf.Book.code, Shelf.Book.reply]
  · intro β Δ e inc r hr
    dsimp only [Record.book] at r hr ⊢
    exact (h.pull inc).atPosition r hr
  · intro β Δ e inc g r hg hr
    dsimp +instances only [Shelf.Book.perm,Shelf.Book.destination, Record.book, Record.read] at g r hg hr ⊢
    exact (h.pull inc).actionIndex g r hg hr
  · intro β Δ e inc g k r t hg hk hr a' b'
    dsimp +instances only [Shelf.Book.perm,Shelf.Book.destination, Record.book, Record.read] at g k r t hg hk hr a' b' ⊢
    exact (h.pull inc).compare g r hg hr k t hk a' b'

end ScanData
end Bands

end GI.LogSquared.FrameRAM
end
