module

public import Isomorphism.First.Quartic.Ordinary.RowRank.Play
public import Isomorphism.First.Quartic.Ordinary.RowRank.Pad

@[expose] public section

/-!
# One transition of the padded computation

The leading bit distinguishes a live packet from a completed test.
Dropping the tag and the framed header recovers the packet exactly.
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

namespace Case

variable {r : Tables.Rates} (x : Case r)

abbrev move := Pad.advance x.port x.round
abbrev events := Pad.requests x.port x.round
abbrev result := Pad.finalState (A := x.Packet) (none : Option x.Ready)

theorem live_bit (t : x.Progress) :
    (if (x.wire.tagged t).headD false then ones 1 else ones 0) =
      ones (bit (t.isRight = true)) := by
  cases t with
  | inl _ => rw [Sum.isRight_inl,bit_false Bool.false_ne_true]; rfl
  | inr _ => rw [Sum.isRight_inr,bit_true rfl]; rfl

theorem untag (t : x.Progress) (z : x.Packet) (e : t = .inr z) :
    (x.wire.tagged t).drop 1 = Driver.frame x.header ++ x.packet z := by
  subst t
  rfl

theorem live_eq (t : x.Progress) (z : x.Packet) (e : t = .inr z) :
    x.port.log (x.round z) = x.events t ∧ x.wire.tagged (x.rank z) = x.wire.tagged (x.move t) := by
  subst t
  simp only [events,Pad.requests,move,rank,Pad.advance,and_self]

theorem keep (t : x.Progress) (h : ¬ t.isRight = true) :
    x.events t = [] ∧ x.move t = t := by
  cases t with
  | inl _ => exact ⟨rfl,rfl⟩
  | inr _ => exact (h rfl).elim

theorem live (t : x.Progress) (h : t.isRight = true) :
    ∃ p : x.Packet, t = .inr p := by
  cases t with
  | inl => contradiction
  | inr p => exact ⟨p,rfl⟩

theorem result_eq (t : x.Progress) :
    (if (x.wire.tagged t).headD false then [false] else (x.wire.tagged t).drop 1) =
      x.wire.done (x.result t) := by
  cases t <;> rfl

end Case

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates}
    {T : ∀ d, 5 ≤ d → Tables.Reduction r d} {x : α → Case r}
    (t : ∀ i, (x i).Progress)
    (hw : Word Γ (fun i => (x i).wire.tagged (t i)))
include hw

theorem result :
    Word Γ (fun i => (x i).wire.done ((x i).result (t i))) :=
  (hw.iteTop (Word.bit Γ false) (hw.drop (Num.const Γ 1))).congr fun i =>
    (x i).result_eq (t i)

theorem move (ports : Ports Γ (fun i => (x i).port) T)
    (h : Rows.Measured Γ (fun i => (x i).row)) :
    Plays Γ (fun i => (x i).events (t i)) (fun i => (x i).wire.tagged ((x i).move (t i))) := by
  have flag : Num Γ (fun i => bit ((t i).isRight = true)) :=
    Word.congr (hw.iteTop (Num.const Γ 1).ones (Num.const Γ 0).ones)
      (fun i => (x i).live_bit (t i))
  apply Plays.cases flag
  · let yes := @Subtype.val α (fun i => (t i).isRight = true)
    choose z eq using fun i : {i // (t i).isRight = true} =>
      (x i.val).live (t i.val) i.property
    have raw := ((hw.reindex yes).drop (Num.const _ 1)).congr
      (fun i => (x (yes i)).untag (t (yes i)) (z i) (eq i))
    have hz := (Fields.split (w := fun i => (x (yes i)).header)
      (tail := fun i => (x (yes i)).packet (z i)) raw).2
    exact (round (x := fun i => x (yes i)) (h.reindex yes) z hz (ports.reindex yes)).congr
      (fun i => ((x (yes i)).live_eq (t (yes i)) (z i) (eq i)).1)
      (fun i => ((x (yes i)).live_eq (t (yes i)) (z i) (eq i)).2)
  · let no := @Subtype.val α (fun i => ¬ (t i).isRight = true)
    exact (Plays.done (hw.reindex no)).congr
      (fun i => ((x i.val).keep (t i.val) i.property).1.symm)
      (fun i => congrArg (x i.val).wire.tagged ((x i.val).keep (t i.val) i.property).2.symm)

end GI.Quartic.OrdinaryRAM.Regular.RowTrial

