module

public import Isomorphism.LogSquared.LocalRAM.RankStep
public import Isomorphism.LogSquared.LocalRAM.RankWidth

@[expose] public section

/-! # Playing the entire padded loop with one bounded state -/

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

abbrev path (t : x.Progress) := Pad.atTime x.port x.round t
abbrev scripts (t : x.Progress) := Pad.piece x.port x.round t x.fuel
abbrev serial (t : x.Progress) (n : ℕ) := x.wire.tagged (x.path t n)
abbrev spin := Pad.resume x.port x.round none x.fuel

theorem update (t : x.Progress) (n : ℕ) :
    x.wire.tagged (x.move (x.path t n)) = x.serial t (n+1) :=
  congrArg x.wire.tagged (Function.iterate_succ_apply' x.move n t).symm

theorem log_spin (t : x.Progress) :
    (List.finRange x.fuel).flatMap (x.scripts t) = x.port.log (x.spin t) :=
  Pad.log_eq x.port x.round _ x.fuel t

theorem output_spin (t : x.Progress) :
    x.wire.done (x.result (x.path t x.fuel)) = x.wire.done (x.port.output (x.spin t)) :=
  congrArg x.wire.done (Pad.output_eq x.port x.round _ x.fuel t)

end Run

variable {α : Type} {Γ : Formula.Context α} {r : ℕ}
    {x : α → Run r}
    (ports : Ports Γ x)
    (h : Row.LongBasis Γ (fun i => (x i).row))
include ports h

variable (t : ∀ i, (x i).Progress)

omit h in
theorem turns :
    Fold.Turn Γ (fun i => (x i).fuel) (fun i => (x i).scripts (t i))
      (fun i => (x i).serial (t i)) := by
  intro β Δ e inc j _ hw
  have p := ports.pull inc
  let z := fun b => (x (e b)).path (t (e b)) (j b).val
  exact (move (x := fun b => x (e b)) z hw p (p.visible.longBasis p.main p.scale)).congr
    (fun _ => rfl) (fun b => (x (e b)).update (t (e b)) (j b).val)

theorem spin (hw : Word Γ (fun i => (x i).wire.tagged (t i))) :
    Plays Γ (fun i => (x i).port.log ((x i).spin (t i)))
      (fun i => (x i).wire.done ((x i).port.output ((x i).spin (t i)))) := by
  have full := Plays.fold (p := fun i => (x i).scripts (t i))
    (u := fun i => (x i).serial (t i)) hw (fuel (x := x) h)
    (turns (x := x) ports t) (limit (x := x) h) (fun i n _ => (x i).short ((x i).path (t i) n))
  have cut := full.finish
    (v := fun i => (x i).wire.done ((x i).result ((x i).path (t i) (x i).fuel)))
    (fun e hv => result (x := fun b => x (e b))
      (fun b => (x (e b)).path (t (e b)) (x (e b)).fuel) hv)
  exact cut.congr (fun i => (x i).log_spin (t i)) (fun i => (x i).output_spin (t i))

end Rank

end GI.LogSquared.Wide.Wire.Sweep
end
