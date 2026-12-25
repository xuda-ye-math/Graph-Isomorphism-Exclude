module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.LocalJob

@[expose] public section

/-!
# The two paths through a single orbit entry

Remove the local accounting charge when comparing the actual script
and result. A successful first search asks nothing. A seed delegates
the entry to the table call with that same seed.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Source

variable (u : Source) (a b : u.Orbit) (f : u.Answers)

theorem one_hit (y : (u.equation a b).Reply) (hy : (u.first a b).out = .inl y) :
    (u.one a b).requests f = [] ∧ (u.one a b).run f = y.answer := by
  dsimp only [one,GI.Vector.Affine.Job.Seed.localOrbitQuery,OrbitSolver.solve,
    Query.requests,Query.run]
  dsimp only [first,simple,nonprincipal,equation] at hy
  rw [hy]
  exact ⟨rfl,rfl⟩

theorem one_table (z : (u.equation a b).Seed) (hz : (u.first a b).out = .inr z) :
    (u.one a b).requests f = (u.table a b z).requests f ∧
    (u.one a b).run f = (u.table a b z).run f := by
  dsimp only [one,GI.Vector.Affine.Job.Seed.localOrbitQuery,OrbitSolver.solve,
    Query.requests,Query.run]
  dsimp only [first,simple,nonprincipal,equation] at hz
  rw [hz]
  exact ⟨rfl,rfl⟩

theorem entry_requests : (u.entryQuery a b).requests f = (u.one a b).requests f := by
  dsimp only [entryQuery,GI.Vector.Affine.Job.Seed.runOrbitEntry,Query.requests]
  rw [Query.requests_bind,Query.requests,List.append_nil]

theorem entry_run : (u.entryQuery a b).run f = u.entry a b ((u.one a b).run f) :=
  u.w.runOrbitEntry_eq u.s.gamma u.task.leaf.simple u.hn u.task.leaf.size
    u.positions u.support u.s.a.S.tables u.s.a.S.models.aut a b f

end Source

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

