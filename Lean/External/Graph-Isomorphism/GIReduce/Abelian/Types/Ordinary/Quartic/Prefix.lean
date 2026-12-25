module

public import GIReduce.Abelian.Types.Memo

@[expose] public section

/-!
# Consecutive probe and preliminary requests

On every reply stream, even an incorrect one, a preliminary request
terminates the principal comparison. Its immediate predecessor is the
anchor probe, and the request before that is the projected table.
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
    (x y : N.V) (f : Replies N s D C)

private theorem single_request {α : Type} {l : List α} {a : α}
    (hl : l.length ≤ 1) (ha : a ∈ l) : l = [a] := by
  cases l with
  | nil => cases ha
  | cons b bs =>
    cases bs with
    | nil => rw [List.mem_singleton] at ha; rw [ha]
    | cons => simp at hl

theorem finish_suffix (o : Option (Grid N s)) (v : Request C.map.range)
    (hv : Ticket.preliminary v ∈ (finishGrid N s hs hn D C R o).requests f) :
    ∃ I, (finishGrid N s hs hn D C R o).requests f =
      [.table I, .probe (anchor N s hs hn), .preliminary v] := by
  cases o with
  | none => exact (List.not_mem_nil hv).elim
  | some W =>
    simp only [finishGrid,after] at hv ⊢
    by_cases h : 2 ≤ (roster N s hs hn).length
    · rw [ite_eq_left h] at hv ⊢
      cases hw : checkedTop N s hs hn W D R with
      | none =>
        rw [hw] at hv
        exact (List.not_mem_nil hv).elim
      | some I =>
        rw [hw] at hv
        simp only [Query.requests,List.mem_cons,reduceCtorEq,false_or] at hv
        refine ⟨I,?_⟩
        simp only [Query.requests]
        have hsuf := single_request (a := Ticket.preliminary v)
          (l := (finalStage N s hs hn D C R W (f (.table I))
            (f (.probe (anchor N s hs hn)))).requests f)
          (by rw [final_trace,List.length_map]; exact submit_count _ _ _ _ _ _ _ _ _ _ _) hv
        rw [hsuf]
    · rw [ite_eq_right h] at hv
      exact (List.not_mem_nil hv).elim

theorem principal_suffix (v : Request C.map.range)
    (hv : Ticket.preliminary v ∈ (principal N s hs hn D C R x y).requests f) :
    ∃ I, (principal N s hs hn D C R x y).requests f =
      (collect N s hs hn D C x y).requests f ++
        [.table I, .probe (anchor N s hs hn), .preliminary v] := by
  rw [principal_trace,execute,Query.requests_bind] at hv ⊢
  obtain ⟨I,hI⟩ := finish_suffix N s hs hn D C R f _ v
    ((List.mem_append.mp hv).resolve_left (no_preliminary N s hs hn D C x y f v))
  exact ⟨I,congrArg _ hI⟩

end GI.Vector.Affine.Frame.Types
