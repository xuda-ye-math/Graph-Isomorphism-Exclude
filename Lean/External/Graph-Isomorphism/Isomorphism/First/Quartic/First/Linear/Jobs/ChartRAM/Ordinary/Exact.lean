module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Ordinary.Site

@[expose] public section

/-!
# Exact record for the ordinary comparison in the chart

The ordinary fragment is a single reentry followed by two local
transformations. The first removes the added relations. The second
shortens the resulting list. Neither appends an event to the script.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Tasks GI.Height GI.Quartic.Large.Linear.Engine
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Quartic.OrdinaryRAM

namespace Site

variable (y : Site)

theorem ordinary (z : Test y.x.H) :
    ∃ l : Script, y.Records (.ordinary z) l ∧
      y.x.OrdinaryAnswer y.a.hd y.mask z l (y.value (.ordinary z)) := by
  let job := y.x.job y.a.hd y.mask z
  have edge := y.x.cut.account y.x.B y.x.gen y.x.gamma z y.x.L y.x.geometry y.hw rfl
    y.x.moves y.x.uniform y.models y.est y.adm y.pos (A := Mixed.factor y.x.d y.a.e)
  have full : y.x.C.stageGuard y.gate y.first (.ordinary z) →
      y.gate → listGroup y.x.C.relations ≤ listGroup z.right.generators := fun h => h
  let p := job.dispatch y.P y.node y.models y.est y.a.price y.reach y.hl edge.1 edge.2 full
  obtain ⟨l,vis,ans⟩ := job.physical y.A y.P y.a.f y.node y.models y.est y.a.price
    y.reach y.hl edge.1 edge.2 full y.size y.good
  let packed := p.body.bind (fun b => .done (y.x.C.packed b))
  refine ⟨l,?_,p.body.run y.a.f,ans,?_⟩
  · change Callback.visible y.A y.P y.a.f y.node (p.visits y.a.f) (packed.requests y.a.f) l
    unfold packed
    erw [GI.Query.requests_bind,GI.Query.requests,List.append_nil]
    exact vis
  change packed.run y.a.f = _
  unfold packed
  erw [GI.Query.run_bind,GI.Query.run]

end Site
end GI.Quartic.Large.Linear.Jobs.ChartRAM
