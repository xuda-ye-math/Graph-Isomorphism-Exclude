module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Ordinary.Site

@[expose] public section

/-!
# The local matching portion of the mixed script

Even when the chart is asked about an arbitrary test, its scheduled
matching fragment uses the initial test at a selected row. Its
external questions bear the measure of the caller.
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

theorem matching_piece (hs : y.x.C.selected = true) (z : Test y.x.H) :
    (y.piece (.matching z)).body = (y.a.call hs).program ∧
    (y.piece (.matching z)).visits y.a.f = [] := by
  let p := y.x.C.firstOnChart y.x.q y.gate y.go (work y.a.t y.a.j)
    (calls y.a.t y.a.j) y.first y.start z
  change p.body = _ ∧ p.visits y.a.f = []
  unfold p Cover.Chart.firstOnChart
  split
  · exact y.a.exact y.gate y.go y.normalized hs
  · contradiction

theorem matching (hs : y.x.C.selected = true) (z : Test y.x.H) :
    y.Records (.matching z) (y.a.call hs).log ∧
      (y.a.call hs).word = reply y.x.H.subtype (y.value (.matching z)) := by
  obtain ⟨body,vis⟩ := y.matching_piece hs z
  constructor
  · unfold Records
    rw [vis,body]
    have io : (y.a.call hs).port.io = Callback.external y.a.f := by
      funext q
      change (y.a.header ++ q.val.encode,_) = _
      rw [y.header]
      rfl
    unfold Matching.Call.log Regular.RowFocus.Port.log
    rw [io]
    exact Callback.direct y.A y.P y.a.f y.node _
  unfold value
  rw [body]
  exact y.x.reply_eq _

end Site
end GI.Quartic.Large.Linear.Jobs.ChartRAM
