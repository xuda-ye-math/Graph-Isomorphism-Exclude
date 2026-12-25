module

public import Isomorphism.First.Quartic.Ordinary.RowProgram.Pull
public import Isomorphism.First.Quartic.Ordinary.RowPull.LatePull
public import Isomorphism.First.Quartic.Ordinary.Layers.Height

@[expose] public section

/-!
# Fixed programs for both late pullbacks

The operation is valid for every response to the projected coset.
In particular a failed response produces a tagged empty state and
keeps the root exactly as in the successful case.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison

open GI.RAM GI.RAM.Formula
open GI.Quartic.Large.Replay (record)

abbrev LateSide := ∀ r : Supported, r.LateValue → r.joined.Ticket
abbrev LateReceipt (q : LateSide) := Σ r : Supported, Σ z : r.LateValue, (q r z).Reply

def lateReceipt (q : LateSide) (i : LateReceipt q) : Receipt true where
  r := i.1.toEntry
  state := i.1.lateState (some i.2.1)
  answer := (q i.1 i.2.1).job.encodeReply i.2.2
  next := i.1.lateState ((q i.1 i.2.1).restore i.2.2)

def LatePull (q : LateSide) (k : ℕ) (p : Code) : Prop :=
  ∀ (r : Supported) (z : r.LateValue) (y : (q r z).Reply),
    p.Runs k r.x.d
      (record ((q r z).job.encodeReply y) (record (r.lateState (some z)) r.x.visible))
      (record (r.lateState ((q r z).restore y)) r.x.visible)

theorem lateStrip {α : Type} {Γ : Formula.Context α} {x : α → Supported}
    (z : ∀ i, (x i).LateValue) (h : Word Γ (fun i => (x i).lateState (some (z i)))) :
    Word Γ (fun i => (x i).lateWord (z i)) := by
  have hs : Word Γ (fun i => true :: (x i).lateWord (z i)) := h
  exact (hs.drop (Num.const _ 1)).congr fun _ => rfl

def LateFormula (q : LateSide) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} {x : α → Supported},
    Rows.Measured Γ (fun i => (x i).x) →
    ∀ z : ∀ i, (x i).LateValue, Word Γ (fun i => (x i).lateWord (z i)) →
    ∀ y : ∀ i, (q (x i) (z i)).Reply,
    Word Γ (fun i => (q (x i) (z i)).job.encodeReply (y i)) →
    Word Γ (fun i => (x i).lateState ((q (x i) (z i)).restore (y i)))

theorem late_pull (q : LateSide) (f : LateFormula q) (k : ℕ) : ∃ p, LatePull q k p := by
  obtain ⟨p,hp⟩ := Receipt.compile (lateReceipt q) Layers.heightOperations k (by
    intro Γ h hz hy
    have h' := lateStrip (x := fun i : LateReceipt q => i.1) (fun i => i.2.1) hz
    exact f (x := fun i : LateReceipt q => i.1) h (fun i => i.2.1) h' (fun i => i.2.2) hy)
  exact ⟨p,fun r z y => hp ⟨r,z,y⟩⟩

theorem late_first_pull (k : ℕ) : ∃ p, LatePull Supported.firstLate k p :=
  late_pull _ (fun {_ _ x} h => Supported.firstLatePull (x := x) h Layers.heightOperations) k

theorem late_second_pull (k : ℕ) : ∃ p, LatePull Supported.secondLate k p :=
  late_pull _ (fun {_ _ x} h => Supported.secondLatePull (x := x) h Layers.heightOperations) k

end GI.Quartic.OrdinaryRAM.Regular.Comparison
