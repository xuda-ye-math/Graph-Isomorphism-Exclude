module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Replay
public import Isomorphism.First.Quartic.Ordinary.Regular.Visible.Packets
public import Isomorphism.First.Quartic.Ordinary.Elementary.Linear

@[expose] public section

/-!
# Semantics of the actual marked series in a live linear branch
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype


open Layers GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Enumeration

namespace Origin

variable (z : Origin)

abbrev equation := z.x.principalEquation z.q z.active z.v z.fixed
abbrev ports := z.x.principalPorts z.equation z.live.inside
abbrev series := z.task.raisedSeries z.x.F z.q.inside z.active z.x.exact
    z.topSupport z.a.S.tables z.x.scope (z.a.h.linear z.a.j).root z.a.go z.ports
    z.a.S.correct z.a.S.priced

abbrev service : z.Service := z.series.answer z.a.f
abbrev marks := z.program.requests z.service
def fragment := z.x.principal z.q z.active z.live z.v z.fixed
def outcome : Outcome z.a z.task.Reply := observe z.a z.fragment
def current : Outcome z.a z.task.Reply := z.x.result z.q (.active (.linear z.v z.fixed) z.active)

theorem observed : z.current = z.outcome :=
  z.x.linear_eq z.q z.active z.live z.v z.fixed

theorem guards : z.series.Runs z.program z.a.f :=
  z.task.stamped_guards z.x.F z.q.inside z.active z.x.exact z.v z.service
    (z.task.raisedSeries_short z.x.F z.q.inside z.active z.x.exact z.topSupport
      z.a.S.tables z.x.scope (z.a.h.linear z.a.j).root z.a.go z.ports
      z.a.S.correct z.a.S.priced z.a.f)

theorem correct (hf : z.ShortValid) :
    ∀ i ∈ z.marks, z.task.markGood z.x.F z.q.inside z.active i (z.service i) := by
  apply z.series.valid z.program z.a.f z.guards (fun q _ => hf q)
  intro child _ valid
  exact z.a.P.correct _ z.a.f (program_correct z.a.S z.a.h z.a.T z.a.L) valid

set_option maxHeartbeats 500000 in
theorem outcome_eq :
    z.outcome = ⟨(z.program.substitute z.series.apply).run z.a.f,
      z.series.visits z.program z.a.f,(z.program.substitute z.series.apply).requests z.a.f⟩ := by
  unfold outcome fragment Window.principal Window.principalBody Task.raisedLinearFragment
  erw [observe_price,observe_charge]
  dsimp only [observe,Task.raisedController,GI.Tasks.Branch.Series.compose,series,
    program,ports,equation,Window.principalEquation,Source.task,Source.topSupport]

private theorem components {a : Site} {α I : Type} {Reply : I → Type}
    (p : Query Reply α) (S : GI.Tasks.Branch.Series a.go Reply)
    (y : Outcome a α) (h : y = ⟨(p.substitute S.apply).run a.f,
      S.visits p a.f,(p.substitute S.apply).requests a.f⟩) :
    y.value = p.run (S.answer a.f) ∧
    y.children = (p.requests (S.answer a.f)).flatMap (fun t => (S.part t).visits a.f) ∧
    y.queries = (p.requests (S.answer a.f)).flatMap (fun t => (S.part t).body.requests a.f) := by
  subst y
  exact ⟨Query.run_substitute _ _ _,rfl,Query.requests_substitute _ _ _⟩

theorem observations :
    z.outcome.value = z.program.run z.service ∧
    z.outcome.children = z.marks.flatMap (fun t => (z.series.part t).visits z.a.f) ∧
    z.outcome.queries = z.marks.flatMap (fun t => (z.series.part t).body.requests z.a.f) :=
  components (a := z.a) (Reply := z.MarkReply) z.program z.series z.outcome z.outcome_eq

end Origin

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
