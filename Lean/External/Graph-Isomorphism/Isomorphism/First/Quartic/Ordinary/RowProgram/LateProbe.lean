module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.RowProgram.LatePull
public import Isomorphism.First.Quartic.Ordinary.RowPull.LateProbe

@[expose] public section

/-!
# The success test and the two late calls as physical programs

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

def lateMark (q : LateSide) (r : Supported) (z : r.Late) : Bits :=
  match z with
  | none => false :: record (r.lateState none) r.x.visible
  | some y => true :: (visibleUpper r.x.measure (q r y).frame).input

def LateProbe (q : LateSide) (k : ℕ) (p : Code) : Prop :=
  ∀ (r : Supported) (z : r.Late),
    p.Runs k r.x.d (record (r.lateState z) r.x.visible) (lateMark q r z)

def LateQuestion (q : LateSide) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} {x : α → Supported},
    Rows.Measured Γ (fun i => (x i).x) →
    ∀ z : ∀ i, (x i).LateValue, Word Γ (fun i => (x i).lateWord (z i)) →
    Word Γ (fun i => (visibleUpper (x i).x.measure (q (x i) (z i)).frame).input)

theorem late_data {α : Type} {Γ : Formula.Context α} {x : α → Supported}
    (h : Rows.Measured Γ (fun i => (x i).x)) (z : ∀ i, (x i).Late)
    (hz : Word Γ (fun i => (x i).lateState (z i))) :
    Word Γ (fun i => (x i).lateWord ((z i).getD ⟨[],1⟩)) := by
  have n := h.top.degree.add (h.count Layers.heightOperations)
  exact Pullback.content (fun i => (x i).lateNumbered.action) z (n.add n) hz

theorem late_mark {α : Type} {Γ : Formula.Context α} {x : α → Supported}
    (q : LateSide) (f : LateQuestion q)
    (z : ∀ i, (x i).Late)
    (hd : Num Γ (fun i => (x i).x.d)) (hw : Num Γ (fun i => Timing.work (x i).x.d))
    (v : Word Γ (fun i => record ((x i).lateState (z i)) (x i).x.visible)) :
    Word Γ (fun i => lateMark q (x i) (z i)) := by
  obtain ⟨h,hz⟩ := stored Layers.heightOperations (x := fun i => (x i).toEntry)
    (s := fun i => (x i).lateState (z i)) hd hw v
  have yes := f (x := x) h (fun i => (z i).getD ⟨[],1⟩) (late_data (x := x) h z hz)
  apply (hz.iteTop ((Word.bit Γ true).append yes) ((Word.bit Γ false).append v)).congr
  intro i
  cases z i <;> rfl

theorem late_probe (q : LateSide) (f : LateQuestion q) (k : ℕ) :
    ∃ p, LateProbe q k p := by
  let T := Σ r : Supported, r.Late
  let d := fun i : T => i.1.x.d
  let v := fun i : T => record (i.1.lateState i.2) i.1.x.visible
  let out := fun i : T => lateMark q i.1 i.2
  have h := late_mark (x := fun i : T => i.1) q f Sigma.snd
    (Code.degree d v) (Code.work d v) (Code.read d v)
  obtain ⟨p,run⟩ := Code.compile d v k (fun i => i.1.x.hd) out h
  exact ⟨p,fun r z => run ⟨r,z⟩⟩

theorem late_first_probe (k : ℕ) : ∃ p, LateProbe Supported.firstLate k p :=
  late_probe _ (fun {_ _ x} h => Supported.firstLateProbe (x := x) h Layers.heightOperations) k

theorem late_second_probe (k : ℕ) : ∃ p, LateProbe Supported.secondLate k p :=
  late_probe _ (fun {_ _ x} h => Supported.secondLateProbe (x := x) h Layers.heightOperations) k

end GI.Quartic.OrdinaryRAM.Regular.Comparison

