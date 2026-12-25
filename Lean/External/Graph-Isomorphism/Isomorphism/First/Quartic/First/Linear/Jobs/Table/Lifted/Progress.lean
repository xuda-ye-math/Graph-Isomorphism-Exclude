module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Hierarchy

@[expose] public section

/-!
# One complete level through the visible quotient

Validity splits into validity of the matrix and its continuation.
The returned matrix has the required compatible fibers, and the
same invisible subgroup fixes the parent action.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous.Terminal

structure Progress (x : Instance) where
  board : x.session.Board
  fixed : x.μ.ker ≤ board.action.toPerm.ker
  valid : x.session.valid (x.solve board fixed)

namespace Progress

variable {x : Instance} (t : Progress x) (h : 2 ≤ t.board.n)

abbrev rest := x.solve t.board t.fixed
abbrev part := x.stage t.board t.fixed h
abbrev grid := (t.part h).run x.f
abbrev future := x.above t.board t.fixed h (t.grid h)

theorem requests :
    t.rest.requests x.f = (t.part h).requests x.f ++ (t.future h).requests x.f := by
  rw [rest,x.step t.board t.fixed h,Query.requests_bind]

theorem inside (w : x.session.Request) (hw : x.session.used (t.part h) w) : x.session.used t.rest w := by
  rw [Session.used,t.requests h]
  exact List.mem_append_left _ hw

theorem good : x.session.valid (t.part h) :=
  fun w hw => t.valid w (t.inside h w hw)

theorem after : x.session.valid (t.future h) := by
  intro w hw
  apply t.valid
  change x.session.used t.rest w
  rw [Session.used,t.requests h]
  exact List.mem_append_right _ hw

def rise : Progress x where
  board := {
    n := t.board.arity h
    action := t.board.upper h
    cell := t.grid h
    positive := t.board.top h
    bounded := (t.board.parent h).parent_count.trans t.board.bounded
    transitive := t.board.orbit h
    compatible := by
      have exactGrid := Fixed.matrix_exact (x.task t.board t.fixed h) x.f
        ((t.board.parent h).table (entries t.board.cell))
        (fun i j => Row.Enumeration.pair_exact x.service x.R x.t x.hd x.hk x.hg (t.board.parent h)
          t.board.bounded t.fixed t.board.cell i (t.board.primitive h i)
          x.f j t.board.compatible) (t.good h)
      exact exactGrid.symm ▸ (t.board.parent h).compatible t.board.compatible
    small := Fixed.matrix_compact _ x.f fun i j =>
      Row.Enumeration.pair_compact x.service x.R x.t x.hd x.hk x.hg (t.board.parent h)
        t.board.bounded t.fixed t.board.cell i (t.board.primitive h i) x.f j
  }
  fixed := Row.parent_fixed (t.board.parent h) t.fixed
  valid := t.after h

theorem decrease : (t.rise h).board.n < t.board.n :=
  Least.decrease _ _ h

theorem returned : x.session.result t.rest = x.session.result (t.rise h).rest := by
  change x.session.result t.rest = x.session.result (t.future h)
  rw [Session.result,rest,x.step t.board t.fixed h,Query.run_bind]

def next := if h : 2 ≤ t.board.n then t.rise h else t

def events : Script :=
  if h : 2 ≤ t.board.n then x.session.visible (t.part h) else []

theorem log : x.session.visible t.rest = t.events ++ x.session.visible t.next.rest := by
  by_cases p : 2 ≤ t.board.n
  · rw [events,next,dite_eq_left p,dite_eq_left p,Session.visible,t.requests p,List.flatMap_append]
    rfl
  · rw [events,next,dite_eq_right p,dite_eq_right p,List.nil_append]

theorem value : x.session.result t.rest = x.session.result t.next.rest := by
  unfold next
  split
  · exact t.returned _
  · rfl

theorem subset (w : x.session.Request) (hw : x.session.used t.next.rest w) : x.session.used t.rest w := by
  unfold next at hw
  split at hw
  · rename_i p
    rw [Session.used,t.requests p]
    exact List.mem_append_right _ hw
  · exact hw

end Progress

end GI.Quartic.TableRAM.Lifted
