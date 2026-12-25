module

public import Isomorphism.First.Quartic.Ordinary.RowRank.Step
public import Isomorphism.First.Quartic.Ordinary.RowRank.Width

@[expose] public section

/-!
# Physical iteration of the rank tests

The same transition handles every live state. On the final visit
we remove the outer tag or report a failure if the fuel ran out.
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

end Case

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates}
    {T : ∀ d, 5 ≤ d → Tables.Reduction r d} {x : α → Case r}
    (ports : Ports Γ (fun i => (x i).port) T)
    (h : Rows.Measured Γ (fun i => (x i).row))
include ports h

variable (t : ∀ i, (x i).Progress)

theorem turns :
    Fold.Turn Γ (fun i => (x i).fuel) (fun i => (x i).scripts (t i))
      (fun i => (x i).serial (t i)) := by
  intro β Δ e inc j _ hw
  have p : Ports Δ (fun b => (x (e b)).port) T :=
    ⟨fun b => ports.hd (e b),fun b => ports.actual (e b),ports.run,
      fun b => ports.correct (e b),ports.degree.weaken inc,ports.scale.weaken inc,
      ports.header.weaken inc,fun b => ports.good (e b)⟩
  let z := fun b => (x (e b)).path (t (e b)) (j b).val
  exact (move (x := fun b => x (e b)) z hw p (h.weaken inc)).congr
    (fun _ => rfl) (fun b => (x (e b)).update (t (e b)) (j b).val)

theorem spin (hw : Word Γ (fun i => (x i).wire.tagged (t i))) :
    Plays Γ (fun i => (x i).port.log ((x i).spin (t i)))
      (fun i => (x i).wire.done ((x i).port.output ((x i).spin (t i)))) := by
  have full := Plays.fold (p := fun i => (x i).scripts (t i))
    (u := fun i => (x i).serial (t i)) hw (fuel (x := x) h)
    (turns (x := x) ports h t) (limit (x := x) h) (fun i n _ => (x i).short ((x i).path (t i) n))
  have cut := full.finish
    (v := fun i => (x i).wire.done ((x i).result ((x i).path (t i) (x i).fuel)))
    (fun e hv => result (x := fun b => x (e b))
      (fun b => (x (e b)).path (t (e b)) (x (e b)).fuel) hv)
  exact cut.congr (fun i => (x i).log_spin (t i)) (fun i => (x i).output_spin (t i))

end GI.Quartic.OrdinaryRAM.Regular.RowTrial

