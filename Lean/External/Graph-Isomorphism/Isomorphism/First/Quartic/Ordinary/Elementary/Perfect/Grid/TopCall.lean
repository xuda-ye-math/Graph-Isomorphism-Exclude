module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Outer

@[expose] public section

/-!
# The projected table call after the matrix scan

The actual entries are exact under validity of the visited questions.
Consequently the check in the semantic program succeeds. The table
answer is compact by correctness, so its outer clip is the identity.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open Layers

namespace Source

variable (u : Source) (f : u.Answers)

abbrev finish := u.task.orbitTableCall u.s.x.F u.w u.hn u.s.x.exact
  u.support.top u.s.a.S.tables (u.entries f)

abbrev topReply := Solvable.reply u.projected.action ((u.finish f).run f)

variable (hf : u.clean f u.grid)

abbrev limits := u.task.orbit_limits u.s.x.F u.w u.hn u.s.x.exact
  (u.entries f) (u.valid_rows f hf) u.support.top

def topCall : TableRAM.Call where
  d := u.s.a.d
  s := u.s.x.F.degree
  G := u.top.range
  R := u.projected
  t := u.checked f hf
  r := u.s.a.t.rates
  T := u.s.a.S.tables
  j := u.s.x.u
  F := u.s.x.F
  c := u.rules
  mode := .direct
  support := u.limits f hf
  f := f
  header := u.header

theorem direct_requests :
    (u.finish f).requests f = (Ordinary.Table.run u.s.a.S.tables (u.limits f hf)).requests f := by
  dsimp only [finish,Elementary.Task.orbitTableCall]
  rw [dite_eq_left (u.valid_rows f hf),Query.requests_bind,Query.requests,List.append_nil]

theorem top_log :
    (u.topCall f hf).log = u.trace f (u.finish f) := by
  unfold trace
  rw [u.direct_requests f hf]
  rfl

variable (ht : u.clean f (u.finish f))

include ht in
theorem top_valid : (u.topCall f hf).valid := by
  intro z hz
  apply ht z
  rw [u.direct_requests f hf]
  exact hz

include ht in
theorem direct_run : (u.finish f).run f =
    (Ordinary.Table.run u.s.a.S.tables (u.limits f hf)).run f := by
  have compact := (Ordinary.Table.correct u.s.a.S.tables (u.limits f hf) f
    u.s.a.S.correct u.s.a.S.priced (u.top_valid f hf ht)).2
  dsimp only [finish,Elementary.Task.orbitTableCall]
  rw [dite_eq_left (u.valid_rows f hf),Query.run_bind,Query.run]
  exact Linked.Input.clip_eq _ compact

include ht in
theorem top_answer : (u.topCall f hf).answer = u.topReply f := by
  unfold topReply
  erw [u.direct_run f hf ht]
  rfl

end Source

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

