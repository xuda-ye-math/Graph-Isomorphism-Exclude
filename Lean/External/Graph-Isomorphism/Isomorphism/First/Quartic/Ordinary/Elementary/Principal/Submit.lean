module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Shorten
public import GIReduce.Abelian.Types.Ordinary.Stamped

@[expose] public section

/-!
# The exact continuation issued by a marked preliminary request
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


namespace Source

variable (s : Source)

abbrev presentation := s.task.orbitNumbered s.x.F s.x.exact
abbrev Mark := s.task.Mark s.x.F s.q.inside s.active
abbrev MarkReply := s.task.MarkReply s.x.F s.q.inside s.active
abbrev Service := s.task.MarkedService s.x.F s.q.inside s.active

abbrev submitted (w : s.Grid) (t : s.TopAnswer) (b : s.Probe) :=
  submit s.N s.gamma s.task.leaf.simple s.task.leaf.positive
    s.quotient s.chart s.presentation w t b

abbrev pending (w : s.Grid) (t : s.TopAnswer) (b : s.Probe) : Query s.MarkReply s.Answer :=
  Query.reindex (Reply := s.MarkReply) (fun v => (.preliminary v,b)) (s.submitted w t b)

abbrev restored (v : s.ChartCoset) (c : s.ChartAnswer) :=
  (s.question v).restore s.theta (s.shifts v) c

variable (w : s.Grid) (t : s.TopAnswer) (b : s.Probe)

theorem submit_some (v : s.ChartCoset) (hv : s.allowed w t = some v) :
    s.submitted w t b =
      .ask (s.normalized v) (fun c => .done (s.pulled b (s.restored v c))) := by
  unfold submitted submit Projection.Recovery.issue ChartAnswer.issue
  dsimp only
  unfold allowed recovery at hv
  erw [hv]
  rfl

theorem submit_none (hv : s.allowed w t = none) :
    s.submitted w t b = .done none := by
  unfold submitted submit Projection.Recovery.issue ChartAnswer.issue
  dsimp only
  unfold allowed recovery at hv
  erw [hv]

theorem pending_some (v : s.ChartCoset) (hv : s.allowed w t = some v) :
    s.pending w t b =
      .ask (.preliminary (s.normalized v),b) (fun c => .done (s.pulled b (s.restored v c))) := by
  rw [pending,s.submit_some w t b v hv]
  rfl

theorem pending_none (hv : s.allowed w t = none) :
    s.pending w t b = .done none := by
  rw [pending,s.submit_none w t b hv]
  rfl

end Source

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
