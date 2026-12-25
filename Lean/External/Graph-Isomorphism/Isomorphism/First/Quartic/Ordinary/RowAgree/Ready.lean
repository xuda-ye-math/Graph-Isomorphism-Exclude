module

public import Isomorphism.First.Quartic.Ordinary.RowRank.Settle
public import GIReduce.Bound.Height.AlignedTables.Quartic.Common.Ready

@[expose] public section

/-!
# Data carried by a terminal pair

The test of the projected actions uses the compressed product and
the two lifted cosets. They are read from the settled answer alone.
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

namespace Case

variable {r : Tables.Rates} (x : Case r)

abbrev system := x.R.joinLate x.main x.estimates (x.s.contains x.w) x.A x.B
  (x.s.left_aligned x.w) (x.s.right_aligned x.w)

abbrev cuts (l : x.Ready) :=
  x.R.commonCuts x.main x.estimates (x.s.contains x.w) x.B (x.s.right_aligned x.w) l.packet.C

abbrev process (l : x.Ready) := x.toSetup.solve (x.R.commonTrial x.ord x.main x.estimates
  (x.s.contains x.w) x.B (x.s.right_aligned x.w) l.packet.C l.first l.second)

set_option maxHeartbeats 800000 in
theorem settled_correct (ht : x.port.T.Correct) (hp : x.port.T.Priced)
    (good : ∀ q : x.port.Task, q.val.Good (x.port.f q))
    (l : x.Ready) (eq : x.settled = some l) :
    x.system.Correct l := by
  have h : x.system.Concludes x.settled :=
    x.R.settle_exact x.ord x.main x.estimates (x.s.contains x.w) x.A x.B
      (x.s.left_aligned x.w) (x.s.right_aligned x.w) x.u x.scope x.budget x.port.T
      x.fee x.port.f ht hp (fun q _ => good q)
  rw [eq] at h
  exact h

theorem ready_eq (l : x.Ready) :
    x.wire.ready l = Driver.frame (Driver.frame x.header ++ x.packet l.packet) ++
      (Driver.frame (QuarticJoined.present l.packet.C.host l.first) ++
        QuarticJoined.present l.packet.C.host l.second) := rfl

end Case

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates} {x : α → Case r}
    (l : ∀ i, (x i).Ready)
    (hw : Word Γ (fun i => (x i).wire.ready (l i)))
include hw

theorem parts :
    Word Γ (fun i => (x i).packet (l i).packet) ∧
      Word Γ (fun i => QuarticJoined.present (l i).packet.C.host (l i).first) ∧
      Word Γ (fun i => QuarticJoined.present (l i).packet.C.host (l i).second) := by
  obtain ⟨hz,rest⟩ := Fields.split (hw.congr (fun i => (x i).ready_eq (l i)))
  exact ⟨(Fields.split hz).2,Fields.split rest⟩

variable (h : Rows.Measured Γ (fun i => (x i).row))
include h

theorem host : Rows.Panel.Known Γ (fun i => (x i).host (l i).packet) :=
  common (x := x) h (fun i => (l i).packet) (parts (x := x) l hw).1

theorem lists :
    PermList Γ (fun i => (l i).first.generators.map (l i).packet.C.host.action) ∧
      PermList Γ (fun i => (l i).second.generators.map (l i).packet.C.host.action) := by
  have raw := (parts (x := x) l hw).2
  let u := fun i => (l i).packet.C.host.action
  have hs := width (x := x) h
  exact ⟨(Pullback.parts u (fun i => (l i).first) hs raw.1).1,
    (Pullback.parts u (fun i => (l i).second) hs raw.2).1⟩

theorem shifts :
    Scan.Table Γ (fun i => (l i).packet.C.host.action (l i).first.rep) ∧
      Scan.Table Γ (fun i => (l i).packet.C.host.action (l i).second.rep) := by
  have raw := (parts (x := x) l hw).2
  let u := fun i => (l i).packet.C.host.action
  have hs := width (x := x) h
  exact ⟨(Pullback.parts u (fun i => (l i).first) hs raw.1).2,
    (Pullback.parts u (fun i => (l i).second) hs raw.2).2⟩

end GI.Quartic.OrdinaryRAM.Regular.RowTrial

