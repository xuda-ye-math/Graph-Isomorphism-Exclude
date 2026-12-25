module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Layer

@[expose] public section

/-!
# Preserving a compact compatible matrix through a complete stage

The validity argument is local to the requests reached on the current
trace. A stage consumes its own prefix. Its adaptive continuation receives
the corresponding suffix and a new compatible matrix on fewer rows.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Session

open GI.Tables GI.RAM GI.RAM.Formula GI.Faithful
open GI.Quartic.OrdinaryRAM.Regular.Layers

variable {x : Session} {k : ℕ} {hd : 5 ≤ x.d} {M : PrimitiveService x.r x.d k}

structure Progress {x : Session} (hd : 5 ≤ x.d) (M : PrimitiveService x.r x.d k) where
  board : x.Board
  correct : M.Correct
  valid : x.valid (board.solve hd M)

namespace Progress

variable (t : Progress hd M) (h : 2 ≤ t.board.n)

abbrev rest := t.board.solve hd M
abbrev part := t.board.stage hd M h
abbrev grid := (t.part h).run x.f
abbrev future := t.board.above hd M h (t.grid h)

theorem requests :
    t.rest.requests x.f = (t.part h).requests x.f ++ (t.future h).requests x.f := by
  rw [rest,t.board.step hd M h,Query.requests_bind]

theorem inside (w : x.Request) (hw : x.used (t.part h) w) : x.used t.rest w := by
  rw [used,t.requests h]
  exact List.mem_append_left _ hw

theorem good : x.valid (t.part h) :=
  fun w hw => t.valid w (t.inside h w hw)

theorem after : x.valid (t.future h) := by
  intro w hw
  apply t.valid
  change x.used t.rest w
  rw [used,t.requests h]
  exact List.mem_append_right _ hw

def rise : Progress hd M where
  board := {
    n := t.board.arity h
    action := t.board.upper h
    cell := t.grid h
    positive := t.board.top h
    bounded := (t.board.parent h).parent_count.trans t.board.bounded
    transitive := t.board.orbit h
    compatible := by
      have exactGrid := (t.board.parent h).advance_exact x.R t.board.cell x.t
        ((by decide : 1 ≤ 5).trans hd) t.board.bounded (t.board.primitive h)
        M x.f t.correct t.board.compatible t.board.small (t.good h)
      exact exactGrid.symm ▸ (t.board.parent h).compatible t.board.compatible
    small := (t.board.parent h).advance_compact _ _ _ _ _ _ _ _
  }
  correct := t.correct
  valid := t.after h

theorem decrease : (t.rise h).board.n < t.board.n :=
  Least.decrease _ _ h

theorem returned : x.result t.rest = x.result (t.rise h).rest := by
  change x.result t.rest = x.result (t.future h)
  rw [result,rest,t.board.step hd M h,Query.run_bind]

def next := if h : 2 ≤ t.board.n then t.rise h else t

def events : Script :=
  if h : 2 ≤ t.board.n then x.visible (t.part h) else []

theorem log : x.visible t.rest = t.events ++ x.visible t.next.rest := by
  by_cases p : 2 ≤ t.board.n
  · rw [events,next,dite_eq_left p,dite_eq_left p,visible,t.requests p,List.flatMap_append]
    rfl
  · rw [events,next,dite_eq_right p,dite_eq_right p,List.nil_append]

theorem value : x.result t.rest = x.result t.next.rest := by
  unfold next
  split
  · exact t.returned _
  · rfl

theorem subset (w : x.Request) (hw : x.used t.next.rest w) : x.used t.rest w := by
  unfold next at hw
  split at hw
  · rename_i p
    rw [used,t.requests p]
    exact List.mem_append_right _ hw
  · exact hw

end Progress

end GI.Quartic.TableRAM.Session

