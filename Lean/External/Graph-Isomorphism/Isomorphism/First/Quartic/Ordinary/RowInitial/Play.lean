module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Enumeration.Table.Computes
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.RowInitial.Visit

@[expose] public section

/-!
# Replaying the initial dispatch on the frame's own short port

One implementation of table matching suffices at all degrees. The
supplied equations identify it with the table reduction already
chosen by the installation, so the script is precisely the plan's
request sequence with its actual correlated answer.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison.Initial

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open Layers

open GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.Faithful.Linked
open RowFocus

variable {t : Raised.Plan} {T : ∀ d, 5 ≤ d → Tables.Reduction t.rates d}

namespace Visit

variable {α : Type} {Γ : Formula.Context α} (o : Affine.Height.Operations)
    (compute : TableRAM.EnumerationComputes T Timing.work) (v : α → Visit t)
    (actual : ∀ i, (v i).U.S.tables = T (v i).d (v i).hd)
    (h : Rows.Measured Γ (fun i => (v i).x))
include compute actual h

theorem ports : Ports Γ (fun i => (v i).port) T where
  hd i := (v i).hd
  actual i := actual i
  run := compute
  correct i := (v i).U.S.correct
  degree := h.data.parameter
  scale := h.scale
  header := h.data.measure.put
  good i := (v i).a.hf

include o in
theorem play : Plays Γ (fun i => (v i).recorded.log) (fun i => (v i).recorded.answer) := by
  let := fun i => (v i).equality
  have run := RowFocus.dispatch (fun i => (v i).port) (ports compute v actual h)
    (fun i => (v i).D) (fun i => (v i).options) (fun i => (v i).passes)
    (fun _ => 1) (fun i => ((v i).x.s.offsetAction (v i).w)⁻¹)
    (h.diagonal o) (Scan.Table.identity (h.count o)) (h.offset o)
  exact run.congr (fun i => (v i).log.symm) (fun i => (v i).output.symm)

end Visit
end GI.Quartic.OrdinaryRAM.Regular.Comparison.Initial

