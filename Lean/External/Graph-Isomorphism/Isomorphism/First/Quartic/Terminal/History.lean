module

public import Isomorphism.First.Quartic.Terminal.Round

@[expose] public section

/-!
# Matching the reverse source traversal

The query fills a row after recursively processing the tail. At time j
the bounded machine has already visited the final j source clusters.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Active.Terminal.Board

open GI.RAM GI.RAM.First.Labels GI.RAM.Formula GI.Tables GI.Tables.Label.Frontier

variable (T : Board)

def suffix (j : ℕ) := (List.finRange T.m).drop (T.m - j)

def history (j : ℕ) :=
  Label.Frontier.loop T.D.S T.D.B.r T.D.B.t T.D.B.hd T.c (T.suffix j)

def cache (j : ℕ) := (T.history j).run T.D.B.f

theorem small_cache (j : ℕ) (Y : Finset (Fin T.m)) : Compact T.D.B.p (T.cache j Y) :=
  loop_small T.D.S T.D.B.r T.D.B.t T.D.B.hd T.c T.D.B.f (T.suffix j) Y

def tape (j : ℕ) := Codec.nat.put (T.m - j) ++ pair T.base (T.memo (T.cache j))

def rowIndex (j : Fin T.m) : Fin T.m := ⟨T.m - (j.val+1),by omega⟩

def step (j : Fin T.m) : Round :=
  ⟨T,T.rowIndex j,T.cache j.val,T.small_cache j.val⟩

theorem suffix_next (j : Fin T.m) :
    T.suffix (j.val+1) = T.rowIndex j :: T.suffix j.val := by
  have h : T.m - (j.val+1) < (List.finRange T.m).length := by
    rw [List.length_finRange]
    omega
  rw [suffix,suffix,List.drop_eq_getElem_cons h,List.getElem_finRange]
  congr 1
  exact congrArg (fun k => (List.finRange T.m).drop k) (by omega)

theorem first : T.suffix 0 = [] := by simp [suffix]

theorem last : T.suffix T.m = List.finRange T.m := by simp [suffix]

theorem cache_zero : T.cache 0 = Label.Frontier.empty T.D.S := by
  rw [cache,history,first,Label.Frontier.loop,Query.run]

theorem cache_next (j : Fin T.m) :
    T.memo (T.cache (j.val+1)) = (T.step j).output := by
  rw [cache,history,suffix_next,Label.Frontier.loop,Query.run_bind]
  rfl

def stepLog (j : Fin T.m) : List T.D.B.Request := (T.step j).log

def requests := Run.Scan.pad T.m T.stepLog

theorem cumulative (j : ℕ) (hj : j ≤ T.m) :
    (List.range j).flatMap T.requests = (T.history j).requests T.D.B.f := by
  induction j with
  | zero =>
    rw [history,first,Label.Frontier.loop,Query.requests]
    rfl
  | succ j ih =>
    let k : Fin T.m := ⟨j,hj⟩
    rw [List.range_succ,List.flatMap_append,ih (by omega),List.flatMap_singleton]
    have next : T.suffix (j+1) = T.rowIndex k :: T.suffix j := T.suffix_next k
    rw [history,history,next,Label.Frontier.loop,Query.requests_bind]
    unfold requests Run.Scan.pad
    rw [dite_eq_left (show j < T.m from hj)]
    rfl

def task := Label.Frontier.solve T.D.S T.D.B.r T.D.B.t T.D.B.hd T.c

theorem full_log : (List.range T.m).flatMap T.requests = T.task.requests T.D.B.f := by
  rw [cumulative T _ le_rfl,history,last,task,Label.Frontier.solve,Query.requests,
    Query.requests_bind,Query.requests,List.append_nil]

theorem full_answer : T.cache T.m Finset.univ = T.task.run T.D.B.f := by
  rw [cache,history,last,task,Label.Frontier.solve,Query.run,Query.run_bind,Query.run]

end GI.Graph.FirstPlans.Frame.Layers.Active.Terminal.Board
