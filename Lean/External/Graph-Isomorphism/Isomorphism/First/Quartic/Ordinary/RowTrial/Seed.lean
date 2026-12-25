module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import Isomorphism.First.Quartic.Ordinary.RowTrial.Original
public import Isomorphism.First.Quartic.Ordinary.Layers.Height
public import GIReduce.Bound.Height.Joined.Quartic.Expanded

@[expose] public section

/-!
# The first call of a late initializer

The same measured row input represents a direct or duplicated frame.
In the late initializer the identity and the twisting permutation are
passed to an ungrouped comparison. Its result is translated to the
ambient product, then shortened in that product's faithful action.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.RowTrial

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open Layers

open GI.Faithful.Ordinary.Frame GI.Simple RowFocus
open GI.Height

structure Case (r : Tables.Rates) extends Setup r where
  hd : 5 ≤ port.d
  he : frame.Exact
  w : GeneratorCoset (job.cover.group × job.cover.group)
  measure : ℕ
  main : GI.CFSG.Factors
  estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor
  fee : ℕ

namespace Case

variable {r : Tables.Rates} (x : Case r)

abbrev row : Rows.Instance true :=
  ⟨x.port.d,x.hd,x.job,x.frame,x.he,x.w,x.measure⟩
abbrev s := x.row.s
abbrev A := x.s.left x.w
abbrev B := x.s.right x.w
abbrev R := x.s.source x.w
abbrev u := x.s.twist x.w
abbrev size := x.frame.degree + x.frame.markCount true
abbrev target := x.A.covers x.B
abbrev initial := x.R.initialTrial x.ord x.A x.B x.u
abbrev seed := x.toSetup.solve x.initial

end Case

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates}
    {T : ∀ d, 5 ≤ d → Tables.Reduction r d} {x : α → Case r}
    (ports : Ports Γ (fun i => (x i).port) T)
    (h : Rows.Measured Γ (fun i => (x i).row))
include ports h

theorem seed :
    Plays Γ (fun i => (x i).port.log (x i).seed)
      (fun i => QuarticJoined.reply (x i).target ((x i).port.output (x i).seed)) := by
  let o := heightOperations
  have hp := Rows.Panel.Known.panels (p := fun i => (x i).row.panel)
    (fun i => (x i).A) (fun i => (x i).B) (h.left o) (h.right o) (h.panel o)
  have sz := h.top.degree.add (h.count o)
  have hz : Scan.Table Γ (fun i => (x i).target.action 1) := by
    simp only [map_one]
    exact Scan.Table.identity (sz.add sz)
  have hu : Scan.Table Γ (fun i => (x i).u) :=
    (Rows.visible_marks o).mark h.data h.top h.scale h.pointwise
      (fun i => ((x i).s.offset (x i).w).val) h.data.offset
  exact panels (fun i => (x i).toSetup) ports
    (fun i => (x i).A.initialPanel) (fun i => (x i).B.initialPanel)
    (fun i => (x i).A.presented.enlargement) (fun i => (x i).B.presented.enlargement)
    (fun i => (x i).row.display.numbered)
    (fun i => (x i).R.initial_displayed (x i).ord (x i).A (x i).B)
    (fun _ => 1) (fun i => (x i).u) hp (Scan.Table.identity (h.count o)) hu
    (fun i => (x i).target) (fun _ => 1) hz
    (fun i => ((x i).A.initialPanel.Pairs (x i).B.initialPanel).subtype)
    (sz.add sz) hp.cover

end GI.Quartic.OrdinaryRAM.Regular.RowTrial

