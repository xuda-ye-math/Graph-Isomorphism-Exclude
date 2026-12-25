module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.After

@[expose] public section

/-!
# Joining the projected table and the simultaneous comparison

The first segment consists entirely of short requests. Appending
the physical suffix therefore preserves exactly the child visits
and concatenates the two short-answer traces.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.AttachRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Abelian.Preliminary GI.Service GI.RAM.ShortRead.Pullback
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Engine
open ChartRAM GI.Height

namespace Scene

variable (x : Scene)

abbrev script (l : Script) := x.firstLog ++ l
abbrev sample (l : Script) := Jobs.Visible.source x.P x.f x.job x.step (x.script l)

theorem front_records :
    Callback.Records x.W x.P x.f x.node [] (x.projection.requests x.f) x.firstLog :=
  ⟨x.prefixLabels,rfl,x.prefix_visits,x.prefix_queries⟩

theorem trace (l : Script) (h : x.records l x.projected) :
    Jobs.Visible.Trace x.P x.f x.job x.step (x.script l) := by
  change Callback.Records x.W x.P x.f x.node (x.step.visits x.f)
    (x.step.body.requests x.f) (x.script l)
  unfold step
  erw [x.a.visits_on_good x.S x.budget x.large x.small x.go x.gate,
    x.a.body_on_good x.S x.budget x.large x.small x.go x.gate,GI.Query.requests_bind]
  exact x.front_records.append h

theorem returned (l : Script) : (x.sample l).answer = x.output x.projected := by
  change vectorReply x.q.child.frame (x.step.body.run x.f) = _
  unfold step
  erw [x.a.body_on_good x.S x.budget x.large x.small x.go x.gate,GI.Query.run_bind]
  rfl

end Scene

end GI.Quartic.Large.Linear.Jobs.AttachRAM
