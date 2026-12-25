module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Program.Route
public import Isomorphism.First.Quartic.Ordinary.Elementary.Cost.Arms

@[expose] public section

/-!
# Charging each event to the selected branch

Every admissible ticket yields exactly one label. The two projections
of the resulting list are the true child visits and expanded calls,
so the occurrence bound applies to the unexpanded dialogue.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Enumeration
open GI.Faithful.Ordinary.Elementary.Task GI.Tasks

private theorem singletons {α β : Type*} (l : List α) (f : α → List β)
    (one : ∀ z ∈ l, ∃ b, f z = [b]) : (l.flatMap f).length = l.length := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨b,e⟩ := one z List.mem_cons_self
    rw [List.flatMap_cons,e,List.singleton_append,List.length_cons,List.length_cons,
      ih (fun y hy => one y (List.mem_cons_of_mem _ hy))]

namespace Source

variable (u : Source)

abbrev labels := u.path.flatMap (Orbit.events u.routes u.bridge)

theorem label_length : u.labels.length = u.path.length := by
  apply singletons
  intro z hz
  obtain ⟨e,he,_⟩ := Orbit.event_words u.routes u.bridge u.s.a.P u.s.a.f u.s.a.visible
    z (u.admissible z hz)
  exact ⟨e,he⟩

abbrev body := u.s.x.orbitBody u.eqn u.s.live.inside u.w u.hn

theorem project_children : u.labels.filterMap Sum.getLeft? = u.body.visits u.s.a.f :=
  (Orbit.children u.routes u.bridge u.path).trans
    (u.s.x.orbit_visits_eq u.eqn u.s.live.inside u.w u.hn).symm

theorem project_queries :
    u.labels.flatMap (Wire.requests u.s.a.P u.s.a.f u.s.a.node) =
      u.body.body.requests u.s.a.f := by
  refine (Orbit.queries u.routes u.bridge u.s.a.P u.s.a.f u.path).trans ?_
  exact (Query.requests_substitute (u.routes.send u.bridge u.s.a.go) u.s.a.f u.submitted).symm

set_option maxHeartbeats 500000 in
theorem log_length (ok : u.Registered) :
    (u.fullLog u.readChart).length ≤ events u.s.a := by
  have h := u.s.x.perfect_eq u.s.q u.s.active u.s.live u.w u.hn
  have e := congrArg List.length (u.log_eq ok)
  refine le_trans (le_of_eq (e.symm.trans ((List.length_map u.wireEvent).trans u.label_length.symm))) ?_
  apply Cost.count_log u.s.live u.selected
  · rw [h]
    dsimp only [observe,Window.orbit]
    have hc := u.project_children
    dsimp only [body,eqn] at hc
    exact hc
  · rw [h]
    dsimp only [observe,Window.orbit]
    have hq := u.project_queries
    dsimp only [body,eqn] at hq
    exact hq

end Source

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
