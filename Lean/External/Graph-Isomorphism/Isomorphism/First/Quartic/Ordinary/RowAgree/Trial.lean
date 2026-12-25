module

public import Isomorphism.First.Quartic.Ordinary.RowAgree.Panels

@[expose] public section

/-!
# Performing the final common comparison

The successful fixed point tests give both surjections. Hence the
guarded comparison agrees with the explicit trial on the two boards,
including its script and decoded answer in the common host.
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

variable {r : Tables.Rates} (x : Case r) (l : x.Ready) (ok : x.system.Correct l)

abbrev display :=
  x.R.common_displayed x.ord x.main x.estimates (x.s.contains x.w)
    x.B (x.s.right_aligned x.w) l.packet.C l.first l.second ok.first_top ok.second_top

abbrev actual :=
  x.toSetup.solve (l.packet.C.compare (x.cuts l) l.first l.second ok.first_top ok.second_top
    (x.display l ok))

theorem actual_eq : x.actual l ok = x.process l := by
  have hu := (l.packet.C.numbered.topTest_iff _ _).mpr ok.first_top
  have hv := (l.packet.C.numbered.topTest_iff _ _).mpr ok.second_top
  simp only [process,RowSource.commonTrial,dite_eq_left hu,dite_eq_left hv]

end Case

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates} {x : α → Case r}
    (l : ∀ i, (x i).Ready)
    (hw : Word Γ (fun i => (x i).wire.ready (l i)))
include hw
variable (h : Rows.Measured Γ (fun i => (x i).row))
include h
variable {T : ∀ d, 5 ≤ d → Tables.Reduction r d}
    (ports : Ports Γ (fun i => (x i).port) T)
include ports

theorem actual (ok : ∀ i, (x i).system.Correct (l i)) :
    Plays Γ (fun i => (x i).port.log ((x i).actual (l i) (ok i)))
      (fun i => QuarticJoined.reply (l i).packet.C.host
        ((x i).port.output ((x i).actual (l i) (ok i)))) := by
  have a := commonAction (x := x) l hw h
  have b := (shifts (x := x) l hw h).1
  let u := fun i => (l i).first.rep
  let v := fun i => (l i).packet.C.synchronize (l i).first (l i).second
  exact firstBlock (fun i => (x i).toSetup) ports
    (fun i => (l i).packet.C.board ((x i).cuts (l i)) (l i).first (ok i).first_top)
    (fun i => (l i).packet.C.board ((x i).cuts (l i)) (l i).second (ok i).second_top)
    (fun i => (l i).packet.C.subgroupNumbering (l i).first)
    (fun i => (l i).packet.C.subgroupNumbering (l i).second)
    (fun i => (l i).packet.C.numbered) (fun i => (x i).display (l i) (ok i))
    (fun i => ((x i).cuts (l i)).original (u i)) (fun i => ((x i).cuts (l i)).original (v i))
    (commonPanels (x := x) l hw h ok) (a.element u b)
    (a.element v (synchronized (x := x) l hw h))
    (fun i => (l i).packet.C.host) u b
    (fun i => (listGroup (l i).first.generators).subtype) (firstColumn (x := x) l hw h)

theorem process (eq : ∀ i, (x i).settled = some (l i)) :
    Plays Γ (fun i => (x i).port.log ((x i).process (l i)))
      (fun i => QuarticJoined.reply (l i).packet.C.host
        ((x i).port.output ((x i).process (l i)))) := by
  let ok := fun i => (x i).settled_correct (ports.correct i) (ports.priced i) (ports.good i)
    (l i) (eq i)
  exact (actual (x := x) l hw h ports ok).congr
    (fun i => congrArg (x i).port.log ((x i).actual_eq (l i) (ok i)))
    (fun i => congrArg (fun y => QuarticJoined.reply (l i).packet.C.host ((x i).port.output y))
      ((x i).actual_eq (l i) (ok i)))

end GI.Quartic.OrdinaryRAM.Regular.RowTrial

