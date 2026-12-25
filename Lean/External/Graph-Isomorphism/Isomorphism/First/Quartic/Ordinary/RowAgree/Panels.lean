module

public import Isomorphism.First.Quartic.Ordinary.RowAgree.Columns

@[expose] public section

/-!
# The action panels of the common trial

The fixed point certificate implies surjectivity at both top tests.
The subgroup columns are computed by restriction, and the two shifts
use the synchronized top representative.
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
open GI.RAM.ShortRead

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates} {x : α → Case r}
    (l : ∀ i, (x i).Ready)
    (hw : Word Γ (fun i => (x i).wire.ready (l i)))
include hw
variable (h : Rows.Measured Γ (fun i => (x i).row))
include h

theorem commonTop :
    Column Γ (fun i => (l i).packet.C.host)
      (fun i => (l i).packet.C.numbered.action.comp (l i).packet.C.projection.top) := by
  have hc := host (x := x) l hw h
  exact ⟨hc.degree,hc.topDegree,hc.cover,hc.top⟩

theorem commonAction :
    Column Γ (fun i => (l i).packet.C.host) (fun i => ((x i).cuts (l i)).original) := by
  have w := commonCuts (x := x) l hw h
  exact ⟨w.panel.degree,w.panel.marks,w.panel.cover,w.images
    (fun i => (l i).packet.C.source) (fun i => (l i).packet.C.presented.P.lift) w.panel.action⟩

theorem synchronized :
    Scan.Table Γ (fun i => (l i).packet.C.host.action
      ((l i).packet.C.synchronize (l i).first (l i).second)) := by
  have a := shifts (x := x) l hw h
  exact sync (N := fun i => (l i).packet.C.numbered) (fun i => (l i).packet.C.projection.top)
    (commonTop (x := x) l hw h) (fun i => (l i).second.generators) (lists (x := x) l hw h).2
    (fun i => (l i).first.rep) (fun i => (l i).second.rep) a.1 a.2

theorem commonPanels (ok : ∀ i, (x i).system.Correct (l i)) :
    Panels Γ
      (fun i => (l i).packet.C.board ((x i).cuts (l i)) (l i).first (ok i).first_top)
      (fun i => (l i).packet.C.board ((x i).cuts (l i)) (l i).second (ok i).second_top)
      (fun i => (l i).packet.C.subgroupNumbering (l i).first)
      (fun i => (l i).packet.C.subgroupNumbering (l i).second)
      (fun i => (l i).packet.C.numbered) := by
  have a := commonTop (x := x) l hw h
  have b := commonAction (x := x) l hw h
  have c := commonCuts (x := x) l hw h
  have v := lists (x := x) l hw h
  let s := fun i => (l i).first.generators
  let t := fun i => (l i).second.generators
  exact ⟨c.panel.parameter,restrictColumn a s v.1,restrictColumn a t v.2,
    restrictColumn b s v.1,restrictColumn b t v.2,
    ⟨c.panel.topDegree,c.panel.rows,c.panel.numbered,c.panel.numberedRows⟩,c.incidence⟩

theorem firstColumn :
    Column Γ (fun i => (l i).packet.C.subgroupNumbering (l i).first)
      (fun i => (l i).packet.C.host.action.comp (listGroup (l i).first.generators).subtype) := by
  have a := host (x := x) l hw h
  have b : Column Γ (fun i => (l i).packet.C.host) (fun i => (l i).packet.C.host.action) :=
    ⟨a.degree,a.degree,a.cover,a.cover⟩
  exact restrictColumn b (fun i => (l i).first.generators) (lists (x := x) l hw h).1

end GI.Quartic.OrdinaryRAM.Regular.RowTrial

