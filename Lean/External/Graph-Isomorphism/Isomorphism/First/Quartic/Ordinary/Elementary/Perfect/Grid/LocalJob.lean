module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Split
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Dispatch
public import Isomorphism.First.Quartic.Ordinary.Elementary.OrbitController
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Computes

@[expose] public section

/-!
# Local table calls on the orbit grid

These are the actual short queries below the promoted top service.
The root measure belongs to the header of the parent, while support
and the table limits use the local frame.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Vector.Homogeneous.Terminal.Nonprincipal

namespace Source

variable (u : Source)

abbrev rules := OrbitSolver.localRules u.s.a.t.rates OrbitSolver.classifiedExponent

abbrev support := OrbitSolver.localSupport u.s.a.t.rates OrbitSolver.classifiedExponent u.s.x.u

abbrev Short := u.s.x.F.Request u.rules
abbrev Answers := ∀ z : u.Short, z.val.Reply
abbrev header := false :: Codec.nat.put u.s.a.j.measure
abbrev message (f : u.Answers) (z : u.Short) := (u.header ++ z.val.encode,z.val.wireReply (f z))

abbrev grid := u.task.runOrbitEntries u.s.x.F u.w u.hn u.s.active u.s.q.inside
  u.support u.s.a.S.tables u.s.a.S.models.aut

abbrev positions (a : u.Orbit) := u.task.orbit_positions u.s.x.F u.w u.hn u.s.active a u.s.q.inside

variable (a b : u.Orbit)

abbrev one := u.w.localOrbitQuery u.s.gamma u.task.leaf.simple u.hn u.task.leaf.size
  u.positions u.support u.s.a.S.tables u.s.a.S.models.aut a b

abbrev entryQuery := u.w.runOrbitEntry u.s.gamma u.task.leaf.simple u.hn u.task.leaf.size
  u.positions u.support u.s.a.S.tables u.s.a.S.models.aut a b

abbrev classBound := u.w.orbitFrame_class u.s.gamma u.task.leaf.simple u.hn a
abbrev bounds := u.w.orbitFrame_bounds u.s.gamma a u.task.leaf.simple u.hn
  u.s.a.S.models.aut.order u.task.leaf.size
abbrev localSize := u.w.orbitDegree u.s.gamma a u.s.a.S.models.aut.order (u.positions a)

variable (f : u.Answers) (z : (u.equation a b).Seed)

abbrev table := OrbitSolver.useTable (u.classBound a) (u.bounds a) (u.localSize a)
  u.support u.s.a.S.tables (u.simple a) (u.nonprincipal a b) z

def call : TableRAM.Call where
  d := u.s.a.d
  s := Fintype.card _
  G := (u.frame a).G
  R := (u.frame a).available (u.classBound a)
  t := z.selectedTable (u.simple a) (u.nonprincipal a b)
  r := u.s.a.t.rates
  T := u.s.a.S.tables
  j := u.s.x.u
  F := u.s.x.F
  c := u.rules
  mode := .split (OrbitSolver.split (u.classBound a))
  support := OrbitSolver.limits (u.classBound a) (u.bounds a) (u.localSize a) u.support
    (z.selected_small (u.simple a) (u.nonprincipal a b) (u.bounds a))
  f := f
  header := u.header

set_option maxHeartbeats 800000 in
theorem call_log :
    (u.call a b f z).log = ((u.table a b z).requests f).map (u.message f) := rfl

private theorem answer (x : TableRAM.Call) :
    x.answer = Solvable.reply x.R.action (x.outer.run x.f) := rfl

theorem call_run : (u.table a b z).run f = (u.call a b f z).outer.run f := by
  dsimp only [table,OrbitSolver.useTable,Query.run]
  rfl

set_option maxHeartbeats 800000 in
theorem call_answer :
    (u.call a b f z).answer = Solvable.reply (u.localAction a) ((u.table a b z).run f) := by
  refine (answer (u.call a b f z)).trans ?_
  refine (Affine.Seed.reply_eq (M := u.frame a) (u.view a)
    (u.classBound a) ((u.call a b f z).outer.run f)).trans ?_
  exact congrArg (Solvable.reply (u.localAction a)) (u.call_run a b f z).symm

end Source

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

