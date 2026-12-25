module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.RowMeet.Deposit

@[expose] public section

/-!
# The two local programs around an ordinary call

These programs know only the maximum degree, the scale, and the
archived row witness. A single pair of programs applies to every
call over the same table rates.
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

structure Slot (r : Tables.Rates) where
  x : Case r
  q : x.Arrival
  positive : 0 < x.frame.m
  pointwise : FrameTable.Pointwise x.frame

namespace Slot

variable {r : Tables.Rates} (s : Slot r)

abbrev d := s.x.port.d
abbrev entry : Entry true := ⟨s.x.row,s.positive,s.pointwise⟩
abbrev request := s.x.ticket s.q.ready s.q.value
abbrev Reply := s.request.Reply
abbrev input := s.x.token s.q
abbrev probe := true :: s.x.question s.q.ready s.q.value
abbrev answer (y : s.Reply) := s.request.encodeReply y
abbrev output (y : s.Reply) := QuarticJoined.reply s.x.target
  (s.x.restore s.q.ready (s.x.merged s.q.ready s.q.value y))

variable {α : Type} {Γ : Formula.Context α} {b : α → Slot r}
    (hd : Num Γ (fun i => (b i).d)) (hw : Num Γ (fun i => Timing.work (b i).d))
    (ht : Word Γ (fun i => (b i).input))
include hd hw ht

theorem fields :
    Rows.Measured Γ (fun i => (b i).x.row) ∧
    Word Γ (fun i => (b i).x.wire.ready (b i).q.ready) ∧
    Word Γ (fun i => QuarticJoined.present (b i).q.ready.packet.C.host (b i).q.value) := by
  have v := Comparison.stored heightOperations (x := fun i => (b i).entry)
    (s := fun i => (b i).x.payload (b i).q) hd hw ht
  exact ⟨v.1,Fields.split v.2⟩

theorem probe_word : Word Γ (fun i => (b i).probe) := by
  obtain ⟨h,hv,hz⟩ := fields (b := b) hd hw ht
  exact (Word.bit Γ true).append (question (x := fun i => (b i).x) (fun i => (b i).q.ready)
    hv h (fun i => (b i).q.value) hz)

theorem pull_word (y : ∀ i, (b i).Reply) (hy : Word Γ (fun i => (b i).answer (y i))) :
    Word Γ (fun i => (b i).output (y i)) := by
  obtain ⟨h,hv,hz⟩ := fields (b := b) hd hw ht
  have m := merged (x := fun i => (b i).x) (fun i => (b i).q.ready)
    hv h (fun i => (b i).q.value) hz y hy
  exact restore (x := fun i => (b i).x) (fun i => (b i).q.ready) hv h
    (fun i => (b i).x.merged (b i).q.ready (b i).q.value (y i)) m

end Slot

end GI.Quartic.OrdinaryRAM.Regular.RowTrial

