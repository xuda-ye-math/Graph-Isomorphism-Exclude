module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Split.Call

@[expose] public section

/-!
# The exact order and final answer of a split
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Split

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.Layers
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Scene

variable (x : Scene)

abbrev turns := x.series.trace x.asks x.a.f
abbrev probeVisits := x.probe.visits x.a.f
abbrev pairsVisits (p : x.I × x.I) := (x.row p.1 p.2).visits x.a.f
abbrev leaves := x.probeVisits ++ (x.script.flatMap x.pairsVisits ++ [x.finalPort.child])
abbrev result : x.N.Raw := (x.go x.finalPort.child).run x.a.f
abbrev localCallsAt (q : x.B.Child x.node) := (x.go q).requests x.a.f

def ordered (m : x.Matrix) : List (Script.Ask x.N x.I) :=
  (x.script.map (Sum.inl (β := x.Matrix))) ++ [Sum.inr m]

theorem order : x.turns = x.ordered x.cells := by
  have he := Script.trace (x.series.answer x.a.f) x.fee x.A x.S x.base
  exact Eq.trans he (congrArg x.ordered x.collected)

theorem visits : x.action.visits x.a.f = x.leaves := by
  change x.probeVisits ++ x.turns.flatMap (fun q => (x.series.part q).visits x.a.f) = _
  rw [x.order,ordered,List.flatMap_append,List.flatMap_map,List.flatMap_singleton]
  rfl

theorem answer : x.action.body.run x.a.f = x.c.finish x.result := by
  change (x.probe.body.bind (fun r =>
    (x.asks.substitute (x.stage r).apply).bind (fun b => .done (x.c.finish b)))).run x.a.f = _
  rw [Query.run_bind,Query.run_bind,Query.run,Query.run_substitute]
  change (x.c.finish ((Script.program x.fee x.A x.S x.base).run (x.series.answer x.a.f))) = _
  rw [Script.program,Query.run,Query.run_bind]
  erw [x.collected]
  change x.c.finish ((x.go x.finalPort.child).bind (fun b => GI.Query.done b) |>.run x.a.f) = _
  erw [Query.run_bind,Query.run]
  rfl

theorem requests : x.action.body.requests x.a.f = x.probe.body.requests x.a.f ++
    x.turns.flatMap (fun q => (x.series.apply q).requests x.a.f) := by
  change (x.probe.body.bind (fun r =>
    (x.asks.substitute (x.stage r).apply).bind (fun b => .done (x.c.finish b)))).requests x.a.f = _
  rw [Query.requests_bind,Query.requests_bind,Query.requests,List.append_nil,Query.requests_substitute]
  rfl

end Scene

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Split
