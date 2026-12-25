module

public import Isomorphism.First.Quartic.Ordinary.RowProgram.Pull
public import Isomorphism.First.Quartic.Ordinary.RowPull.Early
public import Isomorphism.First.Quartic.Ordinary.Layers.Height

@[expose] public section

/-!
# Fixed programs for both early pullbacks

The operation is valid for every response to the projected coset.
In particular a failed response produces a tagged empty state and
keeps the root exactly as in the successful case.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison

open GI.RAM GI.RAM.Formula
open GI.Quartic.Large.Replay (record)

abbrev EarlySide := ∀ r : Entry false, r.EarlyValue → r.A.Ticket r.B
abbrev EarlyReceipt (q : EarlySide) := Σ r : Entry false, Σ z : r.EarlyValue, (q r z).Reply

def earlyReceipt (q : EarlySide) (i : EarlyReceipt q) : Receipt false where
  r := i.1
  state := i.1.earlyState (some i.2.1)
  answer := (q i.1 i.2.1).job.encodeReply i.2.2
  next := i.1.earlyState ((q i.1 i.2.1).restore i.2.2)

def EarlyPull (q : EarlySide) (k : ℕ) (p : Code) : Prop :=
  ∀ (r : Entry false) (z : r.EarlyValue) (y : (q r z).Reply),
    p.Runs k r.x.d
      (record ((q r z).job.encodeReply y) (record (r.earlyState (some z)) r.x.visible))
      (record (r.earlyState ((q r z).restore y)) r.x.visible)

theorem earlyStrip {α : Type} {Γ : Formula.Context α} {x : α → Entry false}
    (z : ∀ i, (x i).EarlyValue) (h : Word Γ (fun i => (x i).earlyState (some (z i)))) :
    Word Γ (fun i => (x i).earlyWord (z i)) := by
  have hs : Word Γ (fun i => true :: (x i).earlyWord (z i)) := h
  exact (hs.drop (Num.const _ 1)).congr fun _ => rfl

def EarlyFormula (q : EarlySide) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} {x : α → Entry false},
    Rows.Measured Γ (fun i => (x i).x) →
    ∀ z : ∀ i, (x i).EarlyValue, Word Γ (fun i => (x i).earlyWord (z i)) →
    ∀ y : ∀ i, (q (x i) (z i)).Reply,
    Word Γ (fun i => (q (x i) (z i)).job.encodeReply (y i)) →
    Word Γ (fun i => (x i).earlyState ((q (x i) (z i)).restore (y i)))

theorem early_pull (q : EarlySide) (f : EarlyFormula q) (k : ℕ) : ∃ p, EarlyPull q k p := by
  obtain ⟨p,hp⟩ := Receipt.compile (earlyReceipt q) Layers.heightOperations k (by
    intro Γ h hz hy
    have h' := earlyStrip (x := fun i : EarlyReceipt q => i.1) (fun i => i.2.1) hz
    exact f (x := fun i : EarlyReceipt q => i.1) h (fun i => i.2.1) h' (fun i => i.2.2) hy)
  exact ⟨p,fun r z y => hp ⟨r,z,y⟩⟩

theorem early_first_pull (k : ℕ) : ∃ p, EarlyPull Entry.firstEarly k p :=
  early_pull _ (fun {_ _ x} h => Entry.firstEarlyPull (x := x) h Layers.heightOperations) k

theorem early_second_pull (k : ℕ) : ∃ p, EarlyPull Entry.secondEarly k p :=
  early_pull _ (fun {_ _ x} h => Entry.secondEarlyPull (x := x) h Layers.heightOperations) k

end GI.Quartic.OrdinaryRAM.Regular.Comparison
