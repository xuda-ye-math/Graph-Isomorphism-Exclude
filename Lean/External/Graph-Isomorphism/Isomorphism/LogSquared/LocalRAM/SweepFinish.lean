module

public import Isomorphism.LogSquared.LocalRAM.SweepRun
public import Isomorphism.First.Quartic.Ordinary.RowBundle.Join

@[expose] public section

/-! # Reusing the same split table operation for the final bundled grid -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Sweep

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

namespace Job
variable (w : Job)

abbrev grouped := w.t.bundle w.A
abbrev branches := w.x.output (w.R.grid w.fee)
abbrev joined := w.t.assembled w.A w.branches
abbrev room : Room w.x w.a w.Q := ⟨w.W,w.fee,w.space,w.packets⟩
abbrev finish := Recover.send w.x.tables w.space w.packets
  (Route.original w.grouped w.a) w.R.bundled w.joined w.fee

theorem solveLog :
    w.x.log (w.R.grid w.fee) ++ w.x.log w.finish = w.x.log (w.R.solve w.fee) := by
  rw [Route.solve,Port.log_bind]
  rfl

theorem solveOutput : w.x.output w.finish = w.x.output (w.R.solve w.fee) := by
  rw [Port.output,Port.output,Route.solve,Query.run_bind]
  rfl

end Job

variable {α : Type} {Γ : Formula.Context α} {w : α → Job}

namespace Known

variable (h : Known Γ w)
include h

theorem finalSplit : TableLocal.Given Γ (fun b => (w b).grouped.numbered)
    (fun b => (Route.original (w b).grouped (w b).a).split) := by
  have data := h.data.bundle h.parts
  refine ⟨data.topDegree,Num.const _ 0,data.numbered,?_⟩
  let l := fun b => (w b).grouped.numbered.gens
  apply Atom.Probe.mapTables (l := l)
    (fun b => (Route.original (w b).grouped (w b).a).split.localAction)
    (Atom.Probe.count (l := l) (f := fun b => (w b).grouped.numbered.action) data.numbered)
  exact Scan.Table.identity (Num.const _ 0)

theorem finish (hw : Word Γ (fun b => matrix (w b).t (w b).branches)) :
    Plays Γ (fun b => (w b).x.log (w b).finish)
      (fun b => Solvable.reply (w b).t.cover ((w b).x.output (w b).finish)) :=
  recover (x := fun b => (w b).x) (t := fun b => (w b).grouped)
    (M := fun b => (w b).joined) (fun b => (w b).room)
    (fun b => (w b).R.bundled) (fun b => Route.original (w b).grouped (w b).a)
    h.tables (h.data.bundle h.parts) h.finalSplit (h.data.assembled h.parts hw)

theorem solve :
    Plays Γ (fun b => (w b).x.log ((w b).R.solve (w b).fee))
      (fun b => Solvable.reply (w b).t.cover ((w b).x.output ((w b).R.solve (w b).fee))) := by
  have out := h.raw.bind (r := fun b => (w b).x.log (w b).finish)
    (v := fun b => Solvable.reply (w b).t.cover ((w b).x.output (w b).finish))
    (fun e hw => (h.reindex e).finish hw)
  exact out.congr (fun b => (w b).solveLog)
    (fun b => congrArg (Solvable.reply (w b).t.cover) (w b).solveOutput)

end Known

end GI.LogSquared.Wide.Wire.Sweep
end
