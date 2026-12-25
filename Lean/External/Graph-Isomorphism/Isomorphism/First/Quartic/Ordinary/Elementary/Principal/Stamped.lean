module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.SparseHead

@[expose] public section

/-!
# Splitting a complete marked run and certifying its recovered grid
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype


namespace Origin

variable (z : Origin) (d : Delivery z.toSource)

abbrev program := z.task.runStamped z.x.F z.q.inside z.active z.x.exact z.v
abbrev answer := Jobs.vectorReply z.N (d.result z.program)
abbrev remaining := z.tail (d.result z.headStage)

abbrev MarkedCorrect :=
  ∀ t ∈ z.program.requests d.answer, z.task.markGood z.x.F z.q.inside z.active t (d.answer t)

theorem requests :
    z.program.requests d.answer = z.headStage.requests d.answer ++
      (z.remaining d).requests d.answer := by
  rw [program,Task.runStamped,Query.requests_bind,Query.requests,List.append_nil,
    stampRun,Query.requests_bind,Query.requests,List.append_nil,Query.requests_bind]

theorem trace :
    d.trace z.program = d.trace z.headStage ++ d.trace (z.remaining d) := by
  rw [Delivery.trace,z.requests d,List.flatMap_append]

theorem output : z.answer d = d.output (z.remaining d) := by
  rw [answer,Delivery.result,program,Task.runStamped,Query.run_bind,stampRun,
    Query.run_bind,Query.run_bind]
  rfl

abbrev plain := replay z.N z.gamma z.task.leaf.simple z.task.leaf.positive
  z.quotient z.chart d.answer
abbrev scanProgram := collect z.N z.gamma z.task.leaf.simple z.task.leaf.positive
  z.quotient z.chart z.v z.target

theorem scanned : d.result z.headStage = z.scanProgram.run (z.plain d) :=
  first_run _ _ _ _ _ _ _ _ _

theorem scan_short (w : z.Grid) (hw : d.result z.headStage = some w) : z.Short w :=
  collect_short z.N z.gamma z.task.leaf.simple z.task.leaf.positive z.quotient
    z.chart z.v z.target (z.plain d) w ((z.scanned d).symm.trans hw)

theorem scan_valid (hg : z.MarkedCorrect d) :
    Valid z.N z.gamma z.task.leaf.simple z.task.leaf.positive
      z.quotient z.chart (z.plain d) z.scanProgram := by
  rw [MarkedCorrect,z.requests d,headStage,first_trace] at hg
  apply before_collect
  intro t ht hn
  have hm := hg _ (List.mem_append_left _ (List.mem_map.mpr ⟨t,ht,rfl⟩))
  cases t with
  | compare | probe => exact hm.1
  | table => exact hm
  | preliminary y => exact (hn y rfl).elim

set_option maxHeartbeats 550000 in
theorem scan_checked (hg : z.MarkedCorrect d) (w : z.Grid)
    (hw : d.result z.headStage = some w) : z.Valid w := by
  have he : Collected z.N z.gamma z.v z.target (z.scanProgram.run (z.plain d)) :=
    collect_exact z.N z.gamma z.task.leaf.simple z.task.leaf.positive
      z.quotient z.chart z.v z.target (z.plain d) (z.scan_valid d hg)
  rw [(z.scanned d).symm.trans hw] at he
  exact grid_valid z.N z.gamma z.task.leaf.simple z.task.leaf.positive z.v z.target w
    z.quotient z.presentation he

end Origin

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
