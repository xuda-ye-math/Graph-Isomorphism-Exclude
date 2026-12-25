module

public import Isomorphism.LogSquared.LocalRAM.RankPlay
public import Isomorphism.LogSquared.LocalRAM.RankPad

@[expose] public section

/-! # One active step or a silent completed state -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Sweep

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open Bilateral
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.RAM.Quartic.Aligned.Common
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.Quartic.OrdinaryRAM.Regular
open GI.Height GI.Height.Alignment
open GI.RAM.ShortRead
open GI.RAM.Quartic.Aligned.Common
open GI.Faithful.Linked.Presented.Side

namespace Rank

namespace Run

variable {r : ℕ} (x : Run r)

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

end Run

variable {α : Type} {Γ : Formula.Context α} {r : ℕ}
    {x : α → Run r}
    (t : ∀ i, (x i).Progress)
    (hw : Word Γ (fun i => (x i).wire.tagged (t i)))
include hw

theorem result :
    Word Γ (fun i => (x i).wire.done ((x i).result (t i))) :=
  (hw.iteTop (Word.bit Γ false) (hw.drop (Num.const Γ 1))).congr fun i =>
    (x i).result_eq (t i)

theorem move (ports : Ports Γ x)
    (h : Row.LongBasis Γ (fun i => (x i).row)) :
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

end Rank

end GI.LogSquared.Wide.Wire.Sweep
end
