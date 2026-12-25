module

public import Isomorphism.LogSquared.LocalRAM.RankShape

@[expose] public section

/-! # Padding a completed branch without issuing further calls -/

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

namespace Pad

variable {A B : Type} (x : Port)
    (step : A → x.Program (Sum B A)) (fallback : B)

def advance : Sum B A → Sum B A
  | .inl v => .inl v
  | .inr a => x.output (step a)

def requests : Sum B A → Script
  | .inl _ => []
  | .inr a => x.log (step a)

def finalState : Sum B A → B
  | .inl v => v
  | .inr _ => fallback

def resume (n : ℕ) : Sum B A → x.Program B
  | .inl v => .done v
  | .inr a => Joined.loop (R := x.F) (c := x.c) step fallback n a

abbrev atTime (z : Sum B A) (n : ℕ) := (advance x step)^[n] z

abbrev piece (z : Sum B A) (n : ℕ) (j : Fin n) :=
  requests x step (atTime x step z j.val)

theorem log_step (n : ℕ) (z : Sum B A) :
    x.log (resume x step fallback (n+1) z) =
      requests x step z ++ x.log (resume x step fallback n (advance x step z)) := by
  cases z with
  | inl _ => rfl
  | inr _ =>
    rw [resume,Joined.loop,Port.log_bind]
    rfl

theorem output_step (n : ℕ) (z : Sum B A) :
    x.output (resume x step fallback (n+1) z) =
      x.output (resume x step fallback n (advance x step z)) := by
  cases z with
  | inl _ => rfl
  | inr _ =>
    rw [resume,Joined.loop,Port.output,Query.run_bind]
    rfl

theorem log_eq (n : ℕ) (z : Sum B A) :
    (List.finRange n).flatMap (piece x step z n) = x.log (resume x step fallback n z) := by
  induction n generalizing z with
  | zero => cases z <;> rfl
  | succ n ih =>
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map,log_step]
    exact congrArg (requests x step z ++ ·) (ih (advance x step z))

theorem output_eq (n : ℕ) (z : Sum B A) :
    finalState fallback (atTime x step z n) = x.output (resume x step fallback n z) := by
  induction n generalizing z with
  | zero => cases z <;> rfl
  | succ n ih =>
    rw [output_step]
    exact ih (advance x step z)

end Pad

end Rank

end GI.LogSquared.Wide.Wire.Sweep
end
