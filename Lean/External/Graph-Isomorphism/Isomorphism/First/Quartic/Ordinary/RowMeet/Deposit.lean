module

public import Isomorphism.First.Quartic.Ordinary.RowMeet.Restore
public import Isomorphism.First.Quartic.Ordinary.RowJoined.Channel

@[expose] public section

/-!
# Saving the row and the two common cosets

A single tag covers both rejection branches. A successful test retains
the row input and its two witnesses on the tape. This makes the decoder
independent of the short script that produced the witnesses.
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

namespace Case

variable {r : Tables.Rates}

structure Arrival (x : Case r) where
  ready : x.Ready
  value : GeneratorCoset ready.packet.C.group

variable (x : Case r)

def accepted : Option x.Ready → Option x.Arrival
  | none => none
  | some l => (x.localValue l).map (fun z => ⟨l,z⟩)

abbrev arrived := x.accepted x.settled

abbrev payload (q : x.Arrival) :=
  Driver.frame (x.wire.ready q.ready) ++ QuarticJoined.present q.ready.packet.C.host q.value

abbrev token (q : x.Arrival) := record (x.payload q) x.row.visible

def safe : Option x.Arrival → Bits
  | none => [false]
  | some q => true :: x.token q

abbrev deposit := x.safe x.arrived

end Case

def collect (root w : Bits) :=
  let u := w.drop 1
  let y := Fields.skip u
  let z := Driver.frame (Fields.first u) ++ y.drop 1
  if w.headD false then
    if y.headD false then [true,true] ++ (Driver.frame z ++ root) else [false]
  else [false]

theorem no_reply {G : Type} [Group G] {d n : ℕ} (R : Numbered d n G) (root ready : Bits) :
    collect root ([true] ++ (Driver.frame ready ++ QuarticJoined.reply R none)) = [false] := by
  simp only [collect,List.singleton_append,List.drop_succ_cons,List.drop_zero,
    Fields.first_frame,Fields.skip_frame]
  rfl

theorem yes_reply {G : Type} [Group G] {d n : ℕ} (R : Numbered d n G) (root ready : Bits)
    (z : GeneratorCoset G) :
    collect root ([true] ++ (Driver.frame ready ++ QuarticJoined.reply R (some z))) =
      true :: record (Driver.frame ready ++ QuarticJoined.present R z) root := by
  simp only [collect,List.singleton_append,List.drop_succ_cons,List.drop_zero,
    Fields.first_frame,Fields.skip_frame]
  rfl

theorem collect_eq {r : Tables.Rates} (x : Case r) (t : Option x.Ready) :
    collect x.row.visible (x.receipt t) = x.safe (x.accepted t) := by
  cases t with
  | none => rfl
  | some l =>
    simp only [Case.receipt,Case.accepted]
    cases x.localValue l with
    | none => exact no_reply l.packet.C.host x.row.visible (x.wire.ready l)
    | some z => exact yes_reply l.packet.C.host x.row.visible (x.wire.ready l) z

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates}
    {T : ∀ d, 5 ≤ d → Tables.Reduction r d} {x : α → Case r}

theorem collect_word {u v : α → Bits} (hu : Word Γ u) (hv : Word Γ v) :
    Word Γ (fun i => collect (u i) (v i)) := by
  let one := Num.const Γ 1
  have a := hv.drop one
  have y := Fields.skip_word a
  have z := (Fields.frame_word (Fields.first_word a)).append (y.drop one)
  exact hv.iteTop (y.iteTop ((Word.const Γ [true,true]).append ((Fields.frame_word z).append hu))
    (Word.bit Γ false)) (Word.bit Γ false)

theorem deposit (ports : Ports Γ (fun i => (x i).port) T)
    (h : Rows.Measured Γ (fun i => (x i).row))
    (root : Word Γ (fun i => (x i).row.visible)) :
    Plays Γ (fun i => (x i).script) (fun i => (x i).deposit) :=
  (script (x := x) ports h).finish fun e hv =>
    (collect_word (root.reindex e) hv).congr fun i => collect_eq (x (e i)) (x (e i)).settled

end GI.Quartic.OrdinaryRAM.Regular.RowTrial

