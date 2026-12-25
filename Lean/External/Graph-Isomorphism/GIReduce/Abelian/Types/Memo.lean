module

public import GIReduce.Abelian.Types.Stamp

@[expose] public section

/-!
# Preservation of traces and denominator provenance

The stamped program preserves the old trace, and every actual
preliminary request carries an answer obtained on that trace.
-/

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra Module GI.FiniteAlgebra.Solvable GI.Abelian.Types
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G)

open GI.FiniteAlgebra.Transport GI.Abelian.Preliminary GI.Faithful

variable [(listGroup s).Normal] (hs : N.action.Simple) (hn : 0 < N.dimension)
    {Q : Type} [Group Q] (D : Projection (listGroup s) Q) (C : D.Chart N.action)

variable [DecidableEq P] {m : ℕ} (R : Numbered d m Q)
    (x y : N.V) (f : Replies N s D C) (W : Grid N s)

variable (g : MarkedReplies N s D C)

def stampRun : MarkedProgram N s D C N.Clipped :=
  ((firstMarked N s hs hn D C x y).bind (lastMarked N s hs hn D C R)).bind
    fun z => .done (compress N z)

theorem stamp_run :
    (stampRun N s hs hn D C R x y).run g =
      (principal N s hs hn D C R x y).run (replay N s hs hn D C g) := by
  simp only [stampRun,principal,execute,Query.run_bind,first_run,last_run,Query.run]

theorem stamp_trace :
    (stampRun N s hs hn D C R x y).requests g =
      ((principal N s hs hn D C R x y).requests (replay N s hs hn D C g)).map
        (stamp N s D C (memo N s hs hn D C g)) := by
  simp only [stampRun,principal_trace,execute,Query.requests_bind,Query.requests,List.append_nil,
    List.map_append,first_run,first_trace,last_trace]

theorem stamp_local : (stampRun N s hs hn D C R x y).localCost g = 0 := by
  simp only [stampRun,Query.localCost_bind,last_local,Query.localCost,firstMarked,
    Query.reindex_cost,collect_local,add_zero]

theorem occurs_last (o : Option (Grid N s)) (v : Request C.map.range)
    (hv : Ticket.preliminary v ∈ (finishGrid N s hs hn D C R o).requests f) :
    Ticket.probe (anchor N s hs hn) ∈ (finishGrid N s hs hn D C R o).requests f := by
  cases o with
  | none => exact (List.not_mem_nil hv).elim
  | some M =>
    simp only [finishGrid,after] at hv ⊢
    split
    next h =>
      rw [ite_eq_left h] at hv
      cases hM : checkedTop N s hs hn M D R with
      | none =>
        rw [hM] at hv
        exact (List.not_mem_nil hv).elim
      | some I => exact List.mem_cons_of_mem _ List.mem_cons_self
    next h =>
      rw [ite_eq_right h] at hv
      exact (List.not_mem_nil hv).elim

theorem occurs_probe (v : Request C.map.range)
    (hv : Ticket.preliminary v ∈ (principal N s hs hn D C R x y).requests f) :
    Ticket.probe (anchor N s hs hn) ∈ (principal N s hs hn D C R x y).requests f := by
  rw [principal_trace,execute,Query.requests_bind,List.mem_append] at hv ⊢
  exact Or.inr (occurs_last N s hs hn D C R f _ v
    (hv.resolve_left (no_preliminary N s hs hn D C x y f v)))

end GI.Vector.Affine.Frame.Types
