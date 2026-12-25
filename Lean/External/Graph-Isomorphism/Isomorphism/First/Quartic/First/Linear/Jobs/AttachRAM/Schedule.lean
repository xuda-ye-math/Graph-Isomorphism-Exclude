module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Selected

@[expose] public section

/-!
# The complete service schedule for an attachment

A label sequence is recorded for every stage. Substituting the
stage programs then gives the ordinary child visits and external
requests in exactly the order used by the conditional program.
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

namespace Selected

variable (u : Selected)

theorem ordinary_call (z : u.double.TestPair) :
    ∃ l : Script, u.records (.ordinary z) l ∧
      u.double.Answers u.y.x.hd u.y.x.masked u.empty z l (u.value (.ordinary z)) := by
  let t := u.double
  let a := u.y
  let job := t.job a.x.hd a.x.masked u.empty z
  have edge := t.account a.x.hd a.x.masked u.empty z a.hw a.S.models a.S.estimates a.adm a.pos
    (k := a.e)
  let r := job.dispatch a.P a.node a.S.models a.S.estimates a.price a.reach a.hl
    edge.1 edge.2 (t.full z)
  obtain ⟨l,vis,ans⟩ := job.physical a.A a.P a.f a.node a.S.models a.S.estimates a.price
    a.reach a.hl edge.1 edge.2 (t.full z) a.size a.good
  let restore := r.body.bind (fun b => .done (b.map
    (GeneratorCoset.project (Paired.visible t.x.q t.Z))))
  refine ⟨l,?_,r.body.run a.f,ans,?_⟩
  · change Callback.visible a.A a.P a.f a.node (r.visits a.f) (restore.requests a.f) l
    unfold restore
    erw [GI.Query.requests_bind,GI.Query.requests,List.append_nil]
    exact vis
  change restore.run a.f = _
  unfold restore
  erw [GI.Query.run_bind,GI.Query.run,Paired.visible_eq]

structure Schedule where
  events : u.TestAt → Script
  matching : ∀ z, events (.matching z) = u.stage.log
  ordinary : ∀ z, u.double.Answers u.y.x.hd u.y.x.masked u.empty z
    (events (.ordinary z)) (u.value (.ordinary z))
  centers : ∀ p, u.t.Answers u.y.x.hd u.y.x.masked p (events (.centers p)) (u.value (.centers p))
  records : ∀ z, u.records z (events z)

theorem scheduled : Nonempty u.Schedule := by
  choose second hs ans using u.ordinary_call
  choose last hl exit using u.center_call
  let events : u.TestAt → Script
    | .matching _ => u.stage.log
    | .ordinary z => second z
    | .centers p => last p
  refine ⟨events,fun _ => rfl,ans,exit,?_⟩
  intro z
  cases z with
  | matching z => exact (u.match_call z).1
  | ordinary z => exact hs z
  | centers p => exact hl p

namespace Schedule

variable {u} (s : u.Schedule)

abbrev log (p : u.Program) := (u.tests p).flatMap s.events
abbrev script := s.log u.transcript

theorem visible : u.y.observes u.y.program s.script := by
  rw [u.y.general_eq u.hn u.hs]
  let p := u.handlers.relax
  change Callback.visible u.y.A u.y.P u.y.f u.y.node (p.visits u.y.f)
    ((p.body.bind fun b => .done (u.x.C.packed b)).requests u.y.f) _
  erw [GI.Query.requests_bind,GI.Query.requests,List.append_nil]
  unfold p PairedController.body
  erw [GI.Query.requests_substitute]
  exact Callback.Records.flatMap (fun z => (u.piece z).visits u.y.f)
    (fun z => (u.piece z).body.requests u.y.f) s.events (u.tests u.transcript)
      (fun z _ => s.records z)

end Schedule

theorem run_eq : u.y.answer u.y.program = u.x.C.packed (u.raw u.transcript) := by
  rw [u.y.general_eq u.hn u.hs]
  change (u.handlers.relax.body.bind fun b => .done (u.x.C.packed b)).run u.y.f = _
  erw [GI.Query.run_bind,GI.Query.run]
  unfold PairedController.body
  erw [GI.Query.run_substitute]
  rfl

end Selected

end GI.Quartic.Large.Linear.Jobs.AttachRAM
