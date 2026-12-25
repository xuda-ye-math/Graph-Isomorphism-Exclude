module

public import Isomorphism.LogSquared.LocalRAM.RankSettle

@[expose] public section

/-! # Reading the two common cosets from the settled state -/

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

abbrev system := x.R.joinLate x.main.factors x.main.outer_estimates (x.s.contains x.w) x.A x.B
  (x.s.left_aligned x.w) (x.s.right_aligned x.w)

abbrev cuts (l : x.Ready) :=
  x.R.commonCuts x.main.factors x.main.outer_estimates (x.s.contains x.w) x.B (x.s.right_aligned x.w) l.packet.C

abbrev process (l : x.Ready) := x.toDesk.solve x.main (x.R.commonTrial (x.ord x.main) x.main.factors x.main.outer_estimates
  (x.s.contains x.w) x.B (x.s.right_aligned x.w) l.packet.C l.first l.second)
  (Joined.common x.main x.address x.entry x.R (x.ord x.main) (x.s.contains x.w)
    x.B (x.s.right_aligned x.w) l.packet.C l.first l.second)

set_option maxHeartbeats 800000 in
theorem settled_correct (good : ∀ q, Wide.valid q (x.port.f q))
    (l : x.Ready) (eq : x.settled = some l) :
    x.system.Correct l := by
  have h : x.system.Concludes x.settled :=
    Joined.settle_exact x.main x.address x.entry x.R (x.ord x.main) (x.s.contains x.w) x.A x.B
      (x.s.left_aligned x.w) (x.s.right_aligned x.w) x.station.space x.station.tables
      x.fee x.u x.port.f (fun q _ => good q)
  rw [eq] at h
  exact h

theorem ready_eq (l : x.Ready) :
    x.wire.ready l = Driver.frame (Driver.frame x.header ++ x.packet l.packet) ++
      (Driver.frame (QuarticJoined.present l.packet.C.host l.first) ++
        QuarticJoined.present l.packet.C.host l.second) := rfl

end Run

variable {α : Type} {Γ : Formula.Context α} {r : ℕ} {x : α → Run r}
    (l : ∀ i, (x i).Ready)
    (hw : Word Γ (fun i => (x i).wire.ready (l i)))
include hw

theorem parts :
    Word Γ (fun i => (x i).packet (l i).packet) ∧
      Word Γ (fun i => QuarticJoined.present (l i).packet.C.host (l i).first) ∧
      Word Γ (fun i => QuarticJoined.present (l i).packet.C.host (l i).second) := by
  obtain ⟨hz,rest⟩ := Fields.split (hw.congr (fun i => (x i).ready_eq (l i)))
  exact ⟨(Fields.split hz).2,Fields.split rest⟩

variable (h : Row.LongBasis Γ (fun i => (x i).row))
include h

theorem host : Rows.Panel.Known Γ (fun i => (x i).host (l i).packet) :=
  common (x := fun i => (x i).toVisit) h (fun i => (l i).packet) (parts (x := x) l hw).1

theorem lists :
    PermList Γ (fun i => (l i).first.generators.map (l i).packet.C.host.action) ∧
      PermList Γ (fun i => (l i).second.generators.map (l i).packet.C.host.action) := by
  have raw := (parts (x := x) l hw).2
  let u := fun i => (l i).packet.C.host.action
  have hs := width (x := fun i => (x i).toVisit) h
  exact ⟨(Pullback.parts u (fun i => (l i).first) hs raw.1).1,
    (Pullback.parts u (fun i => (l i).second) hs raw.2).1⟩

theorem shifts :
    Scan.Table Γ (fun i => (l i).packet.C.host.action (l i).first.rep) ∧
      Scan.Table Γ (fun i => (l i).packet.C.host.action (l i).second.rep) := by
  have raw := (parts (x := x) l hw).2
  let u := fun i => (l i).packet.C.host.action
  have hs := width (x := fun i => (x i).toVisit) h
  exact ⟨(Pullback.parts u (fun i => (l i).first) hs raw.1).2,
    (Pullback.parts u (fun i => (l i).second) hs raw.2).2⟩

end Rank

end GI.LogSquared.Wide.Wire.Sweep
end
