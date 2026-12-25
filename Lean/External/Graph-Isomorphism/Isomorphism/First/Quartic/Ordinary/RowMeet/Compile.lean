module

public import Isomorphism.First.Quartic.Ordinary.RowMeet.Visible
public import Isomorphism.First.Quartic.Ordinary.RowDialogue.Budget

@[expose] public section

/-!
# Compiling the probe and the pullback of a meeting

Only successful comparisons reach these programs. The compiled
pullback may receive any encoded reply, even on an invalid trace.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.RowTrial

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open Layers

open GI.Faithful.Ordinary.Frame GI.Simple RowFocus
open GI.Height GI.Height.Alignment
open GI.RAM.Quartic.Aligned.Common
open GI.RAM.ShortRead
open GI.Quartic.Large.Replay (record)
open Comparison

structure Gives (r : Tables.Rates) (k : ℕ) (p : Round) : Prop where
  probe : ∀ s : Slot r, p.probe.Runs k s.d s.input s.probe
  pull : ∀ (s : Slot r) (y : s.Reply),
    p.pull.Runs k s.d (record (s.answer y) s.input) (s.output y)

theorem probe_code {α : Type} {r : Tables.Rates} (b : α → Slot r) (k : ℕ) :
    ∃ p : Code, ∀ i, p.Runs k (b i).d (b i).input (b i).probe := by
  let d := fun i => (b i).d
  let v := fun i => (b i).input
  apply Code.compile d v k (fun i => (b i).x.hd)
  exact Slot.probe_word (b := b) (Code.degree d v) (Code.work d v) (Code.read d v)

theorem pull_code {α : Type} {r : Tables.Rates} (b : α → Slot r)
    (y : ∀ i, (b i).Reply) (k : ℕ) :
    ∃ p : Code, ∀ i, p.Runs k (b i).d (record ((b i).answer (y i)) (b i).input)
      ((b i).output (y i)) := by
  let d := fun i => (b i).d
  let v := fun i => record ((b i).answer (y i)) (b i).input
  apply Code.compile d v k (fun i => (b i).x.hd)
  obtain ⟨ha,hb⟩ := Fields.split (w := fun i => (b i).answer (y i))
    (tail := fun i => (b i).input) ((Code.read d v).drop (Num.const _ 1))
  exact Slot.pull_word (b := b) (Code.degree d v) (Code.work d v) hb y ha

/-- Store only the finite data in the sample type. The groups and
the model witness remain in the proposition selecting legal triples. -/
structure Trace where
  d : ℕ
  v : Bits
  w : Bits

def token {r : Tables.Rates} (s : Slot r) : Trace := ⟨s.d,s.input,s.probe⟩

def recovery {r : Tables.Rates} (s : Slot r) (y : s.Reply) : Trace :=
  ⟨s.d,record (s.answer y) s.input,s.output y⟩

theorem compile (r : Tables.Rates) (k : ℕ) : ∃ p : Round, Gives r k p := by
  let A := {x : Trace // ∃ s : Slot r, token s = x}
  let B := {x : Trace // ∃ (s : Slot r) (y : s.Reply), recovery s y = x}
  choose a ha using fun i : A => i.property
  choose b y hb using fun i : B => i.property
  obtain ⟨p,hp⟩ := probe_code a k
  obtain ⟨q,hq⟩ := pull_code b y k
  let h (c : Code) (x : Trace) := c.Runs k x.d x.v x.w
  refine ⟨⟨p,q⟩,?_,?_⟩
  · intro s
    let i : A := ⟨token s,s,rfl⟩
    exact Eq.mp (congrArg (h p) (ha i)) (hp i)
  intro s z
  let i : B := ⟨recovery s z,s,z,rfl⟩
  exact Eq.mp (congrArg (h q) (hb i)) (hq i)

end GI.Quartic.OrdinaryRAM.Regular.RowTrial
