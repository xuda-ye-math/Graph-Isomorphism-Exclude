module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Enumeration.Table.Computes
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Answer
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Ports
public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Run
public import Isomorphism.First.Quartic.Ordinary.Layers.Compose

@[expose] public section

/-!
# The terminal query and its update after the last answer
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open Layers

open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.Completion
open GI.Faithful.Ordinary.TopPrincipal
open scoped IsMulCommutative GI.Faithful.Layer.Slice


open GI.RAM.First.Quartic.Inflation.Affine.Terminal


structure Leaf where
  s : Port
  correct : s.T.Correct
  priced : s.T.Priced
  z : Point s.d
  hg : GammaHat s.d z.M.G
  hz : z.M.Bounds (s.j.single s.hd).measure
  hm : z.M.dimension ≤ s.j.measure^2
  ht : Nat.clog 2 (Nat.card z.M.G) ≤ s.F.topLog
  a : ℕ
  H : Matching.Support s.c s.r (Matching.extent a) s.j

namespace Leaf

variable (w : Leaf)

abbrev L := Fourth.limits w.hz w.hm w.z.engine w.z.y w.hg w.ht w.H
abbrev first := Table.run w.s.T w.L
abbrev answer := w.first.run w.s.f
abbrev query := Fourth.run w.hg w.hz w.hm w.ht w.z.C.simple w.H w.s.T w.z.engine w.z.y
abbrev log := w.s.trace w.query
abbrev value := Solvable.reply w.z.u (w.query.run w.s.f)

theorem trace : w.s.trace w.first = w.log := by
  simp only [log,Port.trace,query,first,Fourth.run,Query.requests,Query.requests_bind,
    List.append_nil]

theorem consumed (hv : w.s.valid w.query) : w.s.valid w.first := by
  simp only [Port.valid,query,Fourth.run,Query.requests,Query.requests_bind,List.append_nil] at hv
  exact hv

theorem good (hv : w.s.valid w.query) : w.z.grid.Good (Fintype.card w.z.P) w.answer :=
  Table.correct w.s.T w.L w.s.f w.correct w.priced (w.consumed hv)

theorem value_eq : Solvable.reply w.z.u
    (GI.Vector.Affine.Frame.Coordinate.finish w.z.C.simple w.z.y w.answer) = w.value := by
  simp only [answer,first,value,query,Fourth.run,Query.run,Query.run_bind]

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates}
    {T : ∀ d, 5 ≤ d → Tables.Reduction r d}

theorem play (w : α → Leaf) (tables : TableRAM.EnumerationComputes T Timing.work) (render : RendersAt)
    (ready : Ready Γ T (fun i => (w i).s)) (shown : ShownAt Γ (fun i => (w i).z))
    (hv : ∀ i, (w i).s.valid (w i).query) :
    Plays Γ (fun i => (w i).log) (fun i => (w i).value) := by
  have run := ready.table tables (fun i => (w i).L) (shown.packet render (fun i => (w i).hg))
    (fun i => (w i).consumed (hv i))
  apply (run.congr (fun i => (w i).trace) (fun _ => rfl)).finish
  intro β e hw
  exact ((shown.reindex e).finish (fun i => (w (e i)).answer)
    (fun i => (w (e i)).good (hv (e i))) (fun i => (w (e i)).hg) hw).congr (fun i => (w (e i)).value_eq)

end Leaf


end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External
