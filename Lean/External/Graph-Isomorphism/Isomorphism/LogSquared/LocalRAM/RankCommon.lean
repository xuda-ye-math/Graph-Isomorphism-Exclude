module

public import Isomorphism.LogSquared.LocalRAM.RankReady
public import Isomorphism.First.Quartic.Ordinary.RowAgree.Panels

@[expose] public section

/-! # Synchronizing two common cosets and computing the cut action -/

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

variable {α : Type} {Γ : Formula.Context α} {r : ℕ} {x : α → Run r}
    (l : ∀ i, (x i).Ready)
    (hw : Word Γ (fun i => (x i).wire.ready (l i)))
include hw
variable (h : Row.LongBasis Γ (fun i => (x i).row))
include h

theorem commonCuts (p : Ports Γ x) :
    Rows.Panel.Cuts Γ (p := fun i => (x i).host (l i).packet) (fun i => (x i).cuts (l i)) := by
  have hc := host (x := x) l hw h
  have right : ReadSide Γ (fun i => ((x i).toVisit.second p.main).side) :=
    ⟨⟨p.visible.source true,p.visible.screen.top,fun i => (p.visible.screen.valid i).2⟩,h.right⟩
  refine ⟨hc,?_⟩
  intro β Δ e inc a ha
  exact RowTrial.takeCuts (hc.weaken inc) (fun j => (x (e j)).cuts (l (e j))) a
    ((Classes.weaken right inc).select heightOperations a ha)
    ((Classes.weaken right inc).origin.cutoff heightOperations a ha)

theorem commonTop :
    Column Γ (fun i => (l i).packet.C.host)
      (fun i => (l i).packet.C.numbered.action.comp (l i).packet.C.projection.top) := by
  have hc := host (x := x) l hw h
  exact ⟨hc.degree,hc.topDegree,hc.cover,hc.top⟩

theorem commonAction (p : Ports Γ x) :
    Column Γ (fun i => (l i).packet.C.host) (fun i => ((x i).cuts (l i)).original) := by
  have w := commonCuts (x := x) l hw h p
  exact ⟨w.panel.degree,w.panel.marks,w.panel.cover,w.images
    (fun i => (l i).packet.C.source) (fun i => (l i).packet.C.presented.P.lift) w.panel.action⟩

theorem synchronized :
    Scan.Table Γ (fun i => (l i).packet.C.host.action
      ((l i).packet.C.synchronize (l i).first (l i).second)) := by
  have a := shifts (x := x) l hw h
  exact RowTrial.sync (N := fun i => (l i).packet.C.numbered) (fun i => (l i).packet.C.projection.top)
    (commonTop (x := x) l hw h) (fun i => (l i).second.generators) (lists (x := x) l hw h).2
    (fun i => (l i).first.rep) (fun i => (l i).second.rep) a.1 a.2

theorem commonPanels (p : Ports Γ x) (ok : ∀ i, (x i).system.Correct (l i)) :
    Panels Γ
      (fun i => (l i).packet.C.board ((x i).cuts (l i)) (l i).first (ok i).first_top)
      (fun i => (l i).packet.C.board ((x i).cuts (l i)) (l i).second (ok i).second_top)
      (fun i => (l i).packet.C.subgroupNumbering (l i).first)
      (fun i => (l i).packet.C.subgroupNumbering (l i).second)
      (fun i => (l i).packet.C.numbered) := by
  have a := commonTop (x := x) l hw h
  have b := commonAction (x := x) l hw h p
  have c := commonCuts (x := x) l hw h p
  have v := lists (x := x) l hw h
  let s := fun i => (l i).first.generators
  let t := fun i => (l i).second.generators
  exact ⟨c.panel.parameter,RowTrial.restrictColumn a s v.1,RowTrial.restrictColumn a t v.2,
    RowTrial.restrictColumn b s v.1,RowTrial.restrictColumn b t v.2,
    ⟨c.panel.topDegree,c.panel.rows,c.panel.numbered,c.panel.numberedRows⟩,c.incidence⟩

theorem firstColumn :
    Column Γ (fun i => (l i).packet.C.subgroupNumbering (l i).first)
      (fun i => (l i).packet.C.host.action.comp (listGroup (l i).first.generators).subtype) := by
  have a := host (x := x) l hw h
  have b : Column Γ (fun i => (l i).packet.C.host) (fun i => (l i).packet.C.host.action) :=
    ⟨a.degree,a.degree,a.cover,a.cover⟩
  exact RowTrial.restrictColumn b (fun i => (l i).first.generators) (lists (x := x) l hw h).1

end Rank

end GI.LogSquared.Wide.Wire.Sweep
end
