module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.RowProgram.EarlyPull
public import Isomorphism.First.Quartic.Ordinary.RowPull.EarlyProbe

@[expose] public section

/-!
# The success test and the two early calls as physical programs

The empty case keeps the full saved state and prefixes a negative
marker. The positive case returns exactly the measured projected frame.
The fallback identity coset is used only inside the formula for an
unselected branch. It can never cause a spurious ordinary call.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison

open GI.RAM GI.RAM.Formula GI.RAM.ShortRead
open GI.Quartic.Large.Replay (record)

def earlyMark (q : EarlySide) (r : Entry false) (z : r.Early) : Bits :=
  match z with
  | none => false :: record (r.earlyState none) r.x.visible
  | some y => true :: (visibleUpper r.x.measure (q r y).frame).input

def EarlyProbe (q : EarlySide) (k : ℕ) (p : Code) : Prop :=
  ∀ (r : Entry false) (z : r.Early),
    p.Runs k r.x.d (record (r.earlyState z) r.x.visible) (earlyMark q r z)

def EarlyQuestion (q : EarlySide) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} {x : α → Entry false},
    Rows.Measured Γ (fun i => (x i).x) →
    ∀ z : ∀ i, (x i).EarlyValue, Word Γ (fun i => (x i).earlyWord (z i)) →
    Word Γ (fun i => (visibleUpper (x i).x.measure (q (x i) (z i)).frame).input)

theorem early_data {α : Type} {Γ : Formula.Context α} {x : α → Entry false}
    (h : Rows.Measured Γ (fun i => (x i).x)) (z : ∀ i, (x i).Early)
    (hz : Word Γ (fun i => (x i).earlyState (z i))) :
    Word Γ (fun i => (x i).earlyWord ((z i).getD ⟨[],1⟩)) := by
  have n := h.top.degree.add (h.count Layers.heightOperations)
  exact Pullback.content (fun i => (x i).earlyNumbered.action) z (n.add n) hz

theorem early_mark {α : Type} {Γ : Formula.Context α} {x : α → Entry false}
    (q : EarlySide) (f : EarlyQuestion q)
    (z : ∀ i, (x i).Early)
    (hd : Num Γ (fun i => (x i).x.d)) (hw : Num Γ (fun i => Timing.work (x i).x.d))
    (v : Word Γ (fun i => record ((x i).earlyState (z i)) (x i).x.visible)) :
    Word Γ (fun i => earlyMark q (x i) (z i)) := by
  obtain ⟨h,hz⟩ := stored Layers.heightOperations (x := x)
    (s := fun i => (x i).earlyState (z i)) hd hw v
  have yes := f (x := x) h (fun i => (z i).getD ⟨[],1⟩) (early_data (x := x) h z hz)
  apply (hz.iteTop ((Word.bit Γ true).append yes) ((Word.bit Γ false).append v)).congr
  intro i
  cases z i <;> rfl

theorem early_probe (q : EarlySide) (f : EarlyQuestion q) (k : ℕ) :
    ∃ p, EarlyProbe q k p := by
  let T := Σ r : Entry false, r.Early
  let d := fun i : T => i.1.x.d
  let v := fun i : T => record (i.1.earlyState i.2) i.1.x.visible
  let out := fun i : T => earlyMark q i.1 i.2
  have h := early_mark (x := fun i : T => i.1) q f Sigma.snd
    (Code.degree d v) (Code.work d v) (Code.read d v)
  obtain ⟨p,run⟩ := Code.compile d v k (fun i => i.1.x.hd) out h
  exact ⟨p,fun r z => run ⟨r,z⟩⟩

theorem early_first_probe (k : ℕ) : ∃ p, EarlyProbe Entry.firstEarly k p :=
  early_probe _ (fun {_ _ x} h => Entry.firstEarlyProbe (x := x) h Layers.heightOperations) k

theorem early_second_probe (k : ℕ) : ∃ p, EarlyProbe Entry.secondEarly k p :=
  early_probe _ (fun {_ _ x} h => Entry.secondEarlyProbe (x := x) h Layers.heightOperations) k

end GI.Quartic.OrdinaryRAM.Regular.Comparison

