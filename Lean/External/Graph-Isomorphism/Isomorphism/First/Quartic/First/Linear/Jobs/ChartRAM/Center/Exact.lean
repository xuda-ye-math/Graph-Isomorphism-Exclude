module

public import GIReduce.Abelian.Preliminary.Enumeration.Centers.Handler
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Center.Account

@[expose] public section

/-!
# The center fragment has exactly one reentry

The two routes through a preliminary chart and the general paired
comparison use the same selected center handler. The only operation
after the ordinary reentry is projection to the original pair.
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

open GI.Abelian.Preliminary.Centers

namespace Twin

variable (t : Twin)

variable (hd : 5 ≤ t.x.d) (hm : t.x.L.Masked) (p : t.Pair)
    {w k : ℕ} (hw : t.x.L.Bounded w t.x.s)
    (models : GI.CFSG.Factors) (est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    {v : t.x.I → ℕ} (adm : ∀ i, Admissible (t.x.K i) (v i))
    {j : Internal t.x.d} {R : Frame j} {T : Raised.Plan}
    {X : Tariff.Auxiliary.{1}} (A : AuxWire X)
    (P : (Mixed.family R k X).Program (fun z : R.Request T.rules => z.val.Reply))
    (f : R.ShortAnswers T.rules) (node : Mixed.Ticket R k ⊕ X.Job)
    (price : Mixed.Budget T k)
    (reach : Mixed.Reached R k (state t.x.K v t.x.Q w t.x.n t.x.s))
    (hl : (Mixed.family R k X).label node = (state t.x.K v t.x.Q w t.x.n t.x.s).label)
    (gate : Prop)

abbrev fragment :=
  t.x.cut.enumerationCenters t.x.B t.x.gen t.x.gamma p t.x.L t.x.geometry hw t.x.moves t.x.uniform
    models est adm (P.recall node) price hd reach hl (gate := gate)

theorem physical (hsize : t.x.measure = j.measure)
    (good : ∀ z : R.Request T.rules, z.val.Good (f z)) :
    let u := t.fragment hd p hw models est adm P node price reach hl gate
    ∃ l : Script, Callback.visible A P f node (u.visits f) (u.body.requests f) l ∧
      t.Answers hd hm p l (u.body.run f) := by
  let job := t.job hd hm p
  have edge := t.account hd hm p hw models adm (k := k)
  let r := job.dispatch P node models est price reach hl edge.1 edge.2 (t.full p)
  obtain ⟨l,vis,ans⟩ := job.physical A P f node models est price reach hl edge.1 edge.2
    (t.full p) hsize good
  let restore := r.body.bind (fun b => .done (b.map (GeneratorCoset.project t.read)))
  unfold fragment Cover.Chart.Cut.enumerationCenters
  rw [dite_eq_left t.selected]
  refine ⟨l,?_,r.body.run f,ans,?_⟩
  · change Callback.visible A P f node (r.visits f) (restore.requests f) l
    unfold restore
    erw [GI.Query.requests_bind,GI.Query.requests,List.append_nil]
    exact vis
  change restore.run f = _
  unfold restore
  erw [GI.Query.run_bind,GI.Query.run]

end Twin

namespace Site

variable (y : Site) (hs : y.x.C.selected = true)

abbrev twin := Twin.mk y.x hs

theorem centers (p : GeneratorCoset (y.x.H × y.x.H)) :
    ∃ l : Script, y.Records (.centers p) l ∧
      (y.twin hs).Answers y.a.hd y.mask p l (y.value (.centers p)) :=
  (y.twin hs).physical y.a.hd y.mask p y.hw y.models y.est y.adm y.A y.P y.a.f y.node
    y.a.price y.reach y.hl y.gate y.size y.good

end Site
end GI.Quartic.Large.Linear.Jobs.ChartRAM
