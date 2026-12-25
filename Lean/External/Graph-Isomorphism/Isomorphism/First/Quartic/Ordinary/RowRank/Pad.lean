module

public import Isomorphism.First.Quartic.Ordinary.RowFocus.Port
public import GIReduce.Bound.Height.AlignedTables.Quartic.Iteration.Loop
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Fold

@[expose] public section

/-!
# Rendering a stopping loop as a fixed number of transitions

A terminal state is repeated without sending a request. Projection at
the bound returns the fallback on every remaining live state. This
matches the stopping loop even when there was no strict decrease.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.RowTrial

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open Layers

open GI.Faithful.Ordinary.Frame GI.Simple RowFocus
open GI.Height GI.Height.Alignment
open GI.RAM.Quartic.Aligned.Common

namespace Pad

variable {r : Tables.Rates} {A B : Type} (x : Port r)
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
  | .inr a => Iteration.loop (R := x.F) (c := x.c) step fallback n a

abbrev atTime (z : Sum B A) (n : ℕ) := (advance x step)^[n] z

abbrev piece (z : Sum B A) (n : ℕ) (j : Fin n) :=
  requests x step (atTime x step z j.val)

theorem log_step (n : ℕ) (z : Sum B A) :
    x.log (resume x step fallback (n+1) z) =
      requests x step z ++ x.log (resume x step fallback n (advance x step z)) := by
  cases z with
  | inl _ => rfl
  | inr _ =>
    rw [resume,Iteration.loop,Port.log_bind]
    rfl

theorem output_step (n : ℕ) (z : Sum B A) :
    x.output (resume x step fallback (n+1) z) =
      x.output (resume x step fallback n (advance x step z)) := by
  cases z with
  | inl _ => rfl
  | inr _ =>
    rw [resume,Iteration.loop,Port.output,Query.run_bind]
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

end GI.Quartic.OrdinaryRAM.Regular.RowTrial

