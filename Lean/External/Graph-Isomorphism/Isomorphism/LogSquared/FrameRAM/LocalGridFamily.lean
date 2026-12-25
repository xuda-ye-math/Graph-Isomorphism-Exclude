module

public import Isomorphism.LogSquared.FrameRAM.LocalGridSize
public import Isomorphism.LogSquared.FrameRAM.LocalGridReplay
public import Isomorphism.LogSquared.FrameRAM.LocalLoaded

@[expose] public section

/-! # Packing a sequence of local actions without sharing group types -/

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
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open GI.RAM.Auxiliary.SingleExponential.Double
namespace Tape

def bundle {n : ℕ} (p : Fin n → Tables) := series fun j => deck (p j)

theorem sizeBundle {N n : ℕ} {p : Fin n → Tables} (h : 2 ≤ N) (m : n ≤ N)
    (b : ∀ j, Small N (p j)) : (bundle p).length ≤ N^20 :=
  Size.sequence h _ (by simpa using m : n ≤ N^1) fun j => sizeDeck h (b j)

variable {n : α → ℕ} {p : ∀ i, Fin (n i) → Tables}

structure Family (Γ : Formula.Context α) {n : α → ℕ} (p : ∀ i, Fin (n i) → Tables) : Prop where
  count : Num Γ n
  atIndex : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, Fin (n (e i)), Num Δ (fun i => (j i).val) →
    Seen Δ (fun i => p (e i) (j i))

theorem saveFamily (h : Family Γ p) : Word Γ (fun i => bundle (p i)) :=
  series_word (f := fun i j => deck (p i j)) h.count
    (showDeck (h.atIndex (Δ := Γ.bindFin n) (e := Sigma.fst)
      ⟨some,fun _ _ => rfl⟩ Sigma.snd (Num.finIndex Γ n)))

theorem readFamily (h : Word Γ (fun i => bundle (p i))) : Family Γ p := by
  refine ⟨series_count (f := fun i j => deck (p i j)) h,?_⟩
  intro β Δ e inc j hj
  exact readDeck (p := fun i => p (e i) (j i))
    (series_get (f := fun i j => deck (p (e i) j)) (h.weaken inc) j hj)

variable {z : α → List Tables}

theorem listPack (h : ListRead Γ z) : Word Γ (fun i => bundle (z i).get) :=
  saveFamily (p := fun i => (z i).get) ⟨h.count,h.atIndex⟩

theorem listUnpack (h : Word Γ (fun i => bundle (z i).get)) : ListRead Γ z :=
  let d := readFamily (p := fun i => (z i).get) h
  ⟨d.count,d.atIndex⟩

end Tape
end Local

end Node

end GI.LogSquared.FrameRAM
end
