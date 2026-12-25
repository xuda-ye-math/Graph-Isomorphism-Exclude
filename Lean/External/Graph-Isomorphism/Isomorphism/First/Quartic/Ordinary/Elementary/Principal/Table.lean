module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Checked
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Promotion
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Computes

@[expose] public section

/-!
# The terminal top-table transaction of the principal dialogue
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


open Layers GI.Faithful.Ordinary.Frame

namespace Source

variable (s : Source)

abbrev topHeader := false :: Codec.nat.put s.a.j.measure
abbrev topRules := LinearSolver.localRules s.a.t.rates
abbrev topSupport := LinearSolver.support s.a.t.rates s.x.u
abbrev TopAnswers := s.x.F.ShortAnswers s.topRules
abbrev ShortValid := ∀ z : s.a.R.Request s.a.t.rules, z.val.Good (s.a.f z)
abbrev TopFits (I : s.Table) := s.task.Permitted s.x.F s.x.exact I

abbrev directTable (I : s.Table) :=
  s.task.linearTable s.x.F s.x.exact s.topSupport s.a.S.tables I

abbrev actualTable (I : s.Table) :=
  s.task.raisedTable s.x.F s.x.exact s.topSupport s.a.S.tables
    s.x.scope (s.a.h.linear s.a.j).root I

abbrev topLog (I : s.Table) :=
  ((s.actualTable I).requests s.a.f).map (Promoted.message s.topHeader s.a.f)

abbrev topResult (I : s.Table) := (s.actualTable I).run s.a.f

variable (I : s.Table) (hp : s.TopFits I) (f : s.TopAnswers)

abbrev topLimits := s.task.table_limits s.x.F s.x.exact I s.topSupport hp

def tableCall : TableRAM.Call where
  d := s.a.d
  s := s.x.F.degree
  G := s.Top
  R := s.presentation
  t := I
  r := s.a.t.rates
  T := s.a.S.tables
  j := s.x.u
  F := s.x.F
  c := s.topRules
  mode := .direct
  support := s.topLimits I hp
  f := f
  header := s.topHeader

theorem table_requests :
    (s.directTable I).requests f =
      (Ordinary.Table.run s.a.S.tables (s.topLimits I hp)).requests f := by
  dsimp only [directTable,Task.linearTable]
  rw [dite_eq_left hp,Query.requests_bind,Query.requests,List.append_nil]

theorem table_answer (hf : (s.tableCall I hp f).valid) :
    (s.tableCall I hp f).answer = Jobs.response s.readout ((s.directTable I).run f) := by
  have compact := (Ordinary.Table.correct s.a.S.tables (s.topLimits I hp) f
    s.a.S.correct s.a.S.priced hf).2
  dsimp only [directTable,Task.linearTable]
  rw [dite_eq_left hp,Query.run_bind,Query.run,Linked.Input.clip_eq _ compact]
  rfl

theorem top_simulation (hv : s.ShortValid) :
    ∃ g : s.TopAnswers, (s.tableCall I hp g).valid ∧
      (s.tableCall I hp g).log = s.topLog I ∧
      (s.tableCall I hp g).answer = Jobs.response s.readout (s.topResult I) := by
  obtain ⟨g,hr,hl,hg⟩ := Promoted.simulation (q := s.topRules) (α := s.TopAnswer)
    s.x.scope (s.a.h.linear s.a.j).root s.a.f s.topHeader (s.directTable I)
    (s.task.table_confined s.x.F s.x.exact s.topSupport s.a.S.tables I)
  have ht : (s.tableCall I hp g).valid := by
    intro z hz
    apply hg (fun a _ => hv a) z
    rw [s.table_requests I hp g]
    exact hz
  refine ⟨g,ht,?_,?_⟩
  · rw [s.table_requests I hp g] at hl
    exact hl.symm
  · exact (s.table_answer I hp g ht).trans (congrArg (Jobs.response s.readout) hr.symm)

end Source

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
