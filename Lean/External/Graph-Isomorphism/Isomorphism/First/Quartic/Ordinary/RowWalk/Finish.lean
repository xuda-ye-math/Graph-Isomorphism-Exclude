module

public import Isomorphism.First.Quartic.Ordinary.RowWalk.Branch
public import Isomorphism.First.Quartic.Ordinary.RowBundle.Join
public import Isomorphism.First.Quartic.Ordinary.RowFocus.Direct

@[expose] public section

/-!
# The final top call and the complete linked walk

The exactness of the reached branch matrix implies that its assembled
projection passes validation. This lets the final call use the direct
table interface. Restoration still reads the actual returned word.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.RowFocus

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open Layers


namespace Walk

namespace Job

variable {r : Tables.Rates} (w : Job r)

abbrev grouped := w.t.bundle w.A
abbrev branches := w.x.output w.R.matrixQuery
abbrev joined := w.t.assembled w.A w.branches
abbrev clipped := Linked.Input.clipped w.joined w.m
abbrev finish := w.grouped.recover w.x.T w.R.bundled w.joined

theorem passes (ok : w.Valid) : w.grouped.passes w.clipped = true := by
  have hv := w.R.matrix_exact w.x.f ok.correct ok.priced (fun q _ => ok.good q)
  have he := w.t.assembled_exact w.A w.branches hv
  rw [clipped,Linked.Input.clipped_eq _ (w.t.assembled_short w.A w.branches)]
  exact w.grouped.passes_of_good _ he

variable (ok : w.Valid)

abbrev question := w.grouped.table w.clipped (w.passes ok)
abbrev finalCall := Table.run w.x.T (w.grouped.table_limits w.R.bundled w.clipped (w.passes ok))

theorem finalLog : w.x.log (w.finalCall ok) = w.x.log w.finish := by
  simp only [Port.log,finish,Linked.Input.recover,Query.requests,
    dite_eq_left (w.passes ok),Query.requests_bind,List.append_nil]

theorem finalOutput :
    w.grouped.restore w.clipped (w.x.output (w.finalCall ok)) = w.x.output w.finish := by
  simp only [Port.output,finish,Linked.Input.recover,Query.run,
    dite_eq_left (w.passes ok),Query.run_bind]

theorem solveLog :
    w.x.log w.R.matrixQuery ++ w.x.log w.finish = w.x.log w.R.solve := by
  rw [Linked.Input.Turns.solve,Port.log_bind]
  rfl

theorem solveOutput : w.x.output w.finish = w.x.output w.R.solve := by
  rw [Port.output,Port.output,Linked.Input.Turns.solve,Query.run_bind]
  rfl

end Job

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates} {w : α → Job r}
    {i : ∀ b, Fin (w b).k} {c : ∀ b, Fin (w b).n → Bool}

namespace Known

variable {T : ∀ d, 5 ≤ d → Tables.Reduction r d} (h : Known Γ w)
    (ports : Ports Γ (fun b => (w b).x) T)
include h ports

theorem finish (hw : Word Γ (fun b => matrix (w b).t (w b).branches)) :
    Plays Γ (fun b => (w b).x.log (w b).finish)
      (fun b => Solvable.reply (w b).t.cover ((w b).x.output (w b).finish)) := by
  let y := fun b => (w b).x.output ((w b).finalCall (h.valid b))
  have data : Focus.Data Γ (fun b => (w b).grouped) := h.data.bundle h.parts
  have hv : Word Γ (fun b => matrix (w b).grouped (w b).joined) :=
    h.data.assembled h.parts hw
  have hc : Word Γ (fun b => matrix (w b).grouped (w b).clipped) :=
    (data.cells hv).clipped.encoded
  have call := ports.direct (fun b => (w b).grouped.numbered)
    (fun b => (w b).question (h.valid b))
    (fun b => (w b).grouped.table_limits (w b).R.bundled (w b).clipped
      ((w b).passes (h.valid b)))
    (data.packet hc (fun b => (w b).passes (h.valid b)))
  have out := call.finish (v := fun b => Solvable.reply (w b).t.cover
    ((w b).grouped.restore (w b).clipped (y b))) (fun e hz =>
      (data.reindex e).restore (hc.reindex e) (fun i => y (e i)) hz)
  exact out.congr (fun b => (w b).finalLog (h.valid b))
    (fun b => congrArg (Solvable.reply (w b).t.cover) ((w b).finalOutput (h.valid b)))

theorem solve :
    Plays Γ (fun b => (w b).x.log (w b).R.solve)
      (fun b => Solvable.reply (w b).t.cover ((w b).x.output (w b).R.solve)) := by
  have out := h.raw.bind (r := fun b => (w b).x.log (w b).finish)
    (v := fun b => Solvable.reply (w b).t.cover ((w b).x.output (w b).finish))
    (fun e hw => (h.reindex e).finish (ports.reindex e) hw)
  exact out.congr (fun b => (w b).solveLog)
    (fun b => congrArg (Solvable.reply (w b).t.cover) (w b).solveOutput)

end Known
end Walk
end GI.Quartic.OrdinaryRAM.Regular.RowFocus

