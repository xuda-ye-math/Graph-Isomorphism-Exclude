module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Auxiliary.Chart
public import Isomorphism.First.Quartic.Ordinary.Layers.Options
public import Isomorphism.First.Quartic.First.Linear.Jobs.Packet

@[expose] public section

/-!
# Exact semantics of the last query

The synchronized coset decides whether the second part of the
orbit solver has a query. In the positive case its reply is clipped
by the submitting program itself, before the pivot is restored.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Vector.Affine

namespace Source

variable (u : Source)

abbrev service := u.Request → u.ChartAnswer
abbrev second := u.task.orbitSecond u.s.x.F u.w u.pair

theorem allowed_eq :
    u.w.orbitAllowed u.s.gamma u.base u.π u.readout u.Top.subtype_injective u.pair.1 u.pair.2 =
      u.allowed := rfl

set_option maxHeartbeats 800000 in
theorem orbitOne_eq (v : u.ChartCoset) :
    u.w.orbitOne (u.task.gamma u.s.x.F) (u.task.orbitBase u.s.x.F u.w)
      (u.task.orbitProjection u.s.x.F) (u.task.top u.s.x.F).range.subtype
      (u.task.top u.s.x.F).range.subtype_injective v =
      .ask (u.normalized v) (fun c => .done ((u.question v).restore u.theta (u.shifts v) c)) := by
  dsimp only [Job.Seed.orbitOne,GI.Abelian.Types.ChartAnswer.dialogue,
    GI.Abelian.Preliminary.Request.dialogue,GI.Abelian.Types.ChartAnswer.lifts,
    Job.Seed.orbitRequest,GI.Abelian.Preliminary.chartRequest,normalized,shifts,question,
    oldSide,enter,theta,Elementary.Task.orbitRead,fullChart,Elementary.Task.orbitAction,
    Elementary.Task.orbitRows,quotientRows,readout,Top,π,base]
  rfl

set_option maxHeartbeats 800000 in
theorem second_some (v : u.ChartCoset) (hv : u.allowed = some v) :
    u.second = .ask (u.normalized v) (fun c => .done (u.recovered v c)) := by
  unfold second Elementary.Task.orbitSecond Elementary.Task.orbitStage Job.Seed.orbitStep
  erw [u.allowed_eq,hv]
  dsimp only
  simp only [u.orbitOne_eq]
  dsimp only [Query.bind,Query.substitute,Elementary.Task.orbitSubmit]
  simp only [u.recovered_eq,translated,dim,base,π,readout,Top,Principal.Source.gamma,task]

theorem second_none (hv : u.allowed = none) : u.second = .done none := by
  unfold second Elementary.Task.orbitSecond Elementary.Task.orbitStage Job.Seed.orbitStep
  erw [u.allowed_eq,hv]
  rfl

def chartAsk (r : u.Request) := true :: true :: Jobs.tag .chart (u.chartWord r)

def lastLog (f : u.service) :=
  (u.second.requests f).map fun r => (u.chartAsk r,Jobs.response u.Cover.subtype (f r))

def lastWord (f : u.service) :=
  Jobs.vectorReply u.N (u.second.run f)

end Source

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
