module

public import Isomorphism.LogSquared.FrameRAM.ShelfDisplay
public import Isomorphism.LogSquared.FrameRAM.ShelfLists

@[expose] public section

/-! # Execute the full slice comparison from a certified archive -/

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

open Coupling GI.LogSquared.Wide.Wire.CoordinatePlay
variable {F : ∀ i, ∀ q : Pair (G i), q.Reply}
    (s : PrefixRead.Service Γ (fun i => (v i).act) F)
    (hk : PermList Γ (fun i => (z i).reduced.map (v i).act))
    (hx : PermList Γ (fun i => (z i).scanned.map (v i).act))
include s hk hx

theorem output :
    Word Γ (fun i => Solvable.reply (v i).act ((z i).sliceReply (a i) (F i)).answer) := by
  let _ : ∀ i, DecidableEq (G i) := fun i => (z i).eqG
  have hl : PermList Γ (fun i => (z i).values.map (fun g => (v i).act ((z i).read g))) :=
    Word.congr hx fun i => congrArg (Codec.permutation _).list.put ((z i).liftedValues (v i)).symm
  have m := Shelf.View.merge (c := fun i => (z i).book (v i) (a i))
    (h.display a w) (F := F) s (fun i => (z i).reduced) hk
    (fun i => (z i).values) hl (fun i => (z i).domain.member)
    (fun i => (z i).domain.member_iff)
  dsimp +instances only [Record.sliceReply, GI.LogSquared.Positions.Mixed.Blocks.merge,
    Shelf.Book.reply, Shelf.Book.perm, Record.book, Record.values, Record.read] at m ⊢
  exact m

end ScanData
end Bands

end GI.LogSquared.FrameRAM
end
