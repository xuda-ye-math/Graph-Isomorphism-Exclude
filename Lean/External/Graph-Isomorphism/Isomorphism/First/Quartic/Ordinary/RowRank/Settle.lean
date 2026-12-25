module

public import Isomorphism.First.Quartic.Ordinary.RowRank.Open

@[expose] public section

/-!
# Physical script for settling an independent pair

The initial script and the bounded iteration together realize exactly
the short requests of the mathematical stabilizer procedure.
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

abbrev settle := x.R.settle x.ord x.main x.estimates (x.s.contains x.w) x.A x.B
  (x.s.left_aligned x.w) (x.s.right_aligned x.w) x.u x.scope x.budget x.port.T x.fee

abbrev settled := x.port.output x.settle

theorem log_settle :
    x.port.log x.seed ++ x.port.log (x.spin x.start) = x.port.log x.settle := by
  simp only [settle,RowSource.settle,Iteration.fixed,Port.log,Query.requests,
    Query.requests_bind,List.map_append,start,initialValue,Port.output,seed,Setup.solve]
  cases x.A.accept x.B x.u ((x.initial.solve x.ord x.scope x.budget x.port.T).run x.port.f)
    <;> rfl

theorem out_settle :
    x.wire.done (x.port.output (x.spin x.start)) = x.wire.done x.settled := by
  simp only [settled,settle,RowSource.settle,Iteration.fixed,start,initialValue,Port.output,
    seed,Setup.solve,Query.run,Query.run_bind]
  cases x.A.accept x.B x.u ((x.initial.solve x.ord x.scope x.budget x.port.T).run x.port.f)
    <;> rfl

end Case

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates}
    {T : ∀ d, 5 ≤ d → Tables.Reduction r d} {x : α → Case r}
    (ports : Ports Γ (fun i => (x i).port) T)
    (h : Rows.Measured Γ (fun i => (x i).row))
include ports h

theorem settle :
    Plays Γ (fun i => (x i).port.log (x i).settle)
      (fun i => (x i).wire.done (x i).settled) := by
  have a := (seed (x := x) ports h).bind
    (r := fun i => (x i).port.log ((x i).spin (x i).start))
    (v := fun i => (x i).wire.done ((x i).port.output ((x i).spin (x i).start)))
    (fun e hw => spin (x := fun i => x (e i)) (ports.reindex e) (h.reindex e)
      (fun i => (x (e i)).start)
      (open_word (x := fun i => x (e i)) (ports.reindex e) (h.reindex e) hw))
  exact a.congr (fun i => (x i).log_settle) (fun i => (x i).out_settle)

end GI.Quartic.OrdinaryRAM.Regular.RowTrial

