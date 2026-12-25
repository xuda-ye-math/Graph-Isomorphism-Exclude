module

public import Isomorphism.LogSquared.LocalRAM.SweepPanels
public import GIReduce.Bound.LogSquared.Joined.Install

@[expose] public section

/-! # The first trial in the full alphabet at either kind of late address -/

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

structure Visit (e : ℕ) extends Desk e where
  he : frame.Exact
  w : GeneratorCoset (job.cover.group × job.cover.group)

namespace Visit
variable {e : ℕ} (x : Visit e)

abbrev port := x.toDesk.port
abbrev row : Row := ⟨⟨x.y.d,x.y.hd,x.job,x.frame,x.he,x.y.j.measure⟩,x.w⟩
abbrev s := x.row.hi
abbrev A := x.row.longLeft
abbrev B := x.row.longRight
abbrev R := x.s.source x.w
abbrev u := x.s.twist x.w
abbrev target := x.row.longNumber

variable (main : GI.CFSG)
abbrev ord : Simple.ExceptionalOrder.{0} x.y.d (max 17408 ((2 * GI.CFSG.rootExponent) ^ 2)) :=
  main.aut.order
abbrev initial := x.R.initialTrial (x.ord main) x.A x.B x.u
abbrev seed := x.toDesk.solve main (x.initial main)
  (Joined.initial main x.address x.entry x.R (x.ord main) x.A x.B x.u)

end Visit

variable {e : ℕ} {α : Type} {Γ : Formula.Context α} (main : GI.CFSG)
    (x : α → Visit e)
    (tables : TablesPlay Γ (fun i => (x i).port))
    (ok : ∀ i q, Wide.valid q ((x i).port.f q))
    (h : Visible Γ (fun i => (x i).row))
    (scale : Num Γ (fun i => (Scales.mk (x i).y.d).P))
include tables ok h scale

theorem seed :
    Plays Γ (fun i => (x i).port.log ((x i).seed main))
      (fun i => QuarticJoined.reply (x i).target ((x i).port.output ((x i).seed main))) := by
  have d := h.longBasis main scale
  have hp := Rows.Panel.Known.panels (p := fun i => (x i).row.large)
    (fun i => (x i).A) (fun i => (x i).B) d.left d.right d.panel
  have sz := d.panel.topDegree.add d.panel.marks
  have hz : Scan.Table Γ (fun i => (x i).target.action 1) := by
    simp only [map_one]
    exact Scan.Table.identity (sz.add sz)
  have hu : Scan.Table Γ (fun i => (x i).u) :=
    Word.congr (h.movedOffset main scale true) (fun i => congrArg (Codec.permutation _).put
      (Rows.projected_marks (x i).R true ((x i).s.offset (x i).w).val))
  exact panels main (fun i => (x i).toDesk) tables ok
    (fun i => (x i).A.initialPanel) (fun i => (x i).B.initialPanel)
    (fun i => (x i).A.presented.enlargement) (fun i => (x i).B.presented.enlargement)
    (fun i => ((x i).R.presented true).numbered)
    (fun i => (x i).R.initial_displayed ((x i).ord main) (x i).A (x i).B)
    (fun _ => 1) (fun i => (x i).u) hp (Scan.Table.identity d.panel.marks) hu
    (fun i => (x i).target) (fun _ => 1) hz
    (fun i => ((x i).A.initialPanel.Pairs (x i).B.initialPanel).subtype)
    (sz.add sz) hp.cover
    (fun i => Joined.initial main (x i).address (x i).entry (x i).R
      ((x i).ord main) (x i).A (x i).B (x i).u)

end GI.LogSquared.Wide.Wire.Sweep
end
