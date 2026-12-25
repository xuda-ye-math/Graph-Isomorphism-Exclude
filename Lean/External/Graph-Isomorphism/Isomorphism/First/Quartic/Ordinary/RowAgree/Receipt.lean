module

public import Isomorphism.First.Quartic.Ordinary.RowAgree.Trial

@[expose] public section

/-!
# The full short prefix of the late comparison

A failed stabilization has no further requests. At a fixed point
execute one comparison, retaining the two previous answers for the
ordinary meeting. Only the optional terminal child remains.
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

namespace Case

variable {r : Tables.Rates} (x : Case r)

abbrev localValue (l : x.Ready) := x.port.output (x.process l)

def follow : Option x.Ready → Script
  | none => []
  | some l => x.port.log (x.process l)

def receipt : Option x.Ready → Bits
  | none => [false]
  | some l => [true] ++ (Driver.frame (x.wire.ready l) ++
      QuarticJoined.reply l.packet.C.host (x.localValue l))

abbrev script := x.port.log x.settle ++ x.follow x.settled
abbrev stored := x.receipt x.settled

theorem stop_bit (t : Option x.Ready) :
    (if (x.wire.done t).headD false then ones 0 else ones 1) =
      ones (bit (t = none)) := by
  cases t with
  | none => rw [bit_true rfl]; rfl
  | some l => rw [bit_false (by simp)]; rfl

theorem at_stop (e : x.settled = none) :
    [] = x.follow x.settled ∧ [false] = x.stored := by
  rw [stored,e]
  exact ⟨rfl,rfl⟩

theorem at_ready (l : x.Ready) (e : x.settled = some l) :
    (x.wire.done x.settled).drop 1 = x.wire.ready l ∧
    x.port.log (x.process l) = x.follow x.settled ∧
    [true] ++ (Driver.frame (x.wire.ready l) ++ QuarticJoined.reply l.packet.C.host
      (x.localValue l)) = x.stored := by
  rw [stored,e]
  exact ⟨rfl,rfl,rfl⟩

end Case

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates}
    {T : ∀ d, 5 ≤ d → Tables.Reduction r d} {x : α → Case r}
    (ports : Ports Γ (fun i => (x i).port) T)
    (h : Rows.Measured Γ (fun i => (x i).row))
include ports h

theorem atReady (l : ∀ i, (x i).Ready)
    (eq : ∀ i, (x i).settled = some (l i))
    (w : Word Γ (fun i => (x i).wire.done (x i).settled)) :
    Plays Γ (fun i => (x i).follow (x i).settled) (fun i => (x i).stored) := by
  have hw := (w.drop (Num.const _ 1)).congr fun i => ((x i).at_ready (l i) (eq i)).1
  have run := process (x := x) l hw h ports eq
  have done := run.finish (v := fun i => [true] ++ (Driver.frame ((x i).wire.ready (l i)) ++
      QuarticJoined.reply (l i).packet.C.host ((x i).localValue (l i))))
    (fun e b => (Word.const _ [true]).append ((Fields.frame_word (hw.reindex e)).append b))
  exact done.congr (fun i => ((x i).at_ready (l i) (eq i)).2.1)
    (fun i => ((x i).at_ready (l i) (eq i)).2.2)

theorem follow (w : Word Γ (fun i => (x i).wire.done (x i).settled)) :
    Plays Γ (fun i => (x i).follow (x i).settled) (fun i => (x i).stored) := by
  have halt : Num Γ (fun i => bit ((x i).settled = none)) :=
    Word.congr (w.iteTop (Num.const Γ 0).ones (Num.const Γ 1).ones)
      (fun i => (x i).stop_bit (x i).settled)
  apply Plays.cases halt
  · exact (Plays.done (Word.const _ [false])).congr
      (fun i => ((x i.val).at_stop i.property).1)
      (fun i => ((x i.val).at_stop i.property).2)
  let e := @Subtype.val α (fun i => ¬(x i).settled = none)
  let l := fun i : {i // ¬(x i).settled = none} =>
    (x i.val).settled.get (Option.ne_none_iff_isSome.mp i.property)
  exact atReady (x := fun i => x (e i)) (ports.reindex e) (h.reindex e)
    l (fun _ => (Option.some_get _).symm) (w.reindex e)

theorem script :
    Plays Γ (fun i => (x i).script) (fun i => (x i).stored) :=
  (settle (x := x) ports h).bind (r := fun i => (x i).follow (x i).settled)
    (v := fun i => (x i).stored)
    (fun e w => follow (x := fun i => x (e i)) (ports.reindex e) (h.reindex e) w)

end GI.Quartic.OrdinaryRAM.Regular.RowTrial

