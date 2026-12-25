module

public import Isomorphism.LogSquared.FrameRAM.CascadeList
public import Isomorphism.LogSquared.FrameRAM.CascadeSelect
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Fold

@[expose] public section

/-! # Extension-stable bounded iteration and its chronological charges -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
open Blocks.Sections
variable {N B : α → ℕ} {f : α → Policy}
    {s : ∀ i, Fin (N i) → List Ticket} {w : α → ℕ → Bits}

theorem fold (start : Word Γ (fun i => w i 0)) (hn : Num Γ N)
    (turn : Fold.Turn Γ N (fun i j => dialogue (f i) (s i j)) w) (hb : Num Γ B)
    (small : ∀ i j, j ≤ N i → (w i j).length ≤ B i) :
    Stage Γ (fun i => dialogue (f i) ((List.finRange (N i)).flatMap (s i)))
      (fun i => w i (N i)) := by
  intro β Δ e inc
  have t : Fold.Turn Δ (N ∘ e) (fun i j => dialogue (f (e i)) (s (e i) j)) (w ∘ e) :=
    Fold.Turn.pull (N := N) (p := fun i j => dialogue (f i) (s i j)) (u := w) turn inc
  apply (Plays.fold (N := N ∘ e) (p := fun i j => dialogue (f (e i)) (s (e i) j)) (u := w ∘ e)
    (start.weaken inc) (hn.weaken inc) t (hb.weaken inc)
    (fun i => small (e i))).congr
  · exact fun i => flatten (f (e i)) (s (e i)) _
  exact fun _ => rfl

theorem prefixList {n : ℕ} (d : Fin n → List ℕ) (j : ℕ) (h : j ≤ n) :
    Ledger.entries d j h =
    (List.finRange j).flatMap (fun i => d ⟨i.val,i.isLt.trans_le h⟩) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Ledger.entries,List.finRange_succ_last,List.flatMap_append,List.flatMap_map,
      List.flatMap_singleton,ih]
    rfl

theorem entries {n : ℕ} (d : Fin n → List ℕ) :
    Ledger.entries d n le_rfl = (List.finRange n).flatMap d := prefixList d _ _
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
