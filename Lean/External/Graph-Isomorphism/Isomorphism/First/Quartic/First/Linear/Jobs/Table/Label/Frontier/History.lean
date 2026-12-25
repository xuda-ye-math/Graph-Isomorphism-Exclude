module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Frontier.Round

@[expose] public section

/-!
# Matching the reverse source traversal

The query fills a row after recursively processing the tail. At time j
the bounded machine has already visited the final j source clusters.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Subsets

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic.Terminal
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label GI.Tables.Label.Frontier

namespace Board

variable (T : Board)

def suffix (j : ℕ) := (List.finRange T.m).drop (T.m - j)

def history (j : ℕ) :=
  Label.Frontier.loop T.D.S T.D.x.r T.D.x.t T.D.hd T.c (T.suffix j)

def cache (j : ℕ) := (T.history j).run T.D.x.f

theorem small_cache (j : ℕ) (Y : Finset (Fin T.m)) : Compact T.D.x.s (T.cache j Y) :=
  loop_small T.D.S T.D.x.r T.D.x.t T.D.hd T.c T.D.x.f (T.suffix j) Y

def rowIndex (j : Fin T.m) : Fin T.m := ⟨T.m - (j.val+1),by omega⟩

def step (j : Fin T.m) := T.fill (T.cache j.val) (T.rowIndex j)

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
    T.memo (T.cache (j.val+1)) = T.memo ((T.step j).run T.D.x.f) := by
  rw [cache,history,suffix_next,Label.Frontier.loop,Query.run_bind]
  rfl

def stepLog (j : Fin T.m) := T.D.log (T.step j)

theorem cumulative (j : ℕ) (hj : j ≤ T.m) :
    ((List.finRange T.m).take j).flatMap T.stepLog = (T.history j).requests T.D.x.f := by
  induction j with
  | zero =>
    rw [history,first,Label.Frontier.loop,Query.requests]
    rfl
  | succ j ih =>
    let k : Fin T.m := ⟨j,hj⟩
    have lt : j < (List.finRange T.m).length := by rw [List.length_finRange]; exact hj
    rw [List.take_succ_eq_append_getElem lt,List.flatMap_append,List.flatMap_singleton,
      ih (by omega),List.getElem_finRange]
    have next : T.suffix (j+1) = T.rowIndex k :: T.suffix j := T.suffix_next k
    rw [history,history,next,Label.Frontier.loop,Query.requests_bind]
    rfl

theorem full_log : (List.finRange T.m).flatMap T.stepLog = T.D.log T.task := by
  have e := T.cumulative _ le_rfl
  rw [List.take_of_length_le (by rw [List.length_finRange])] at e
  rw [e,history,last,Place.log,task,Label.Frontier.solve,Query.requests,
    Query.requests_bind,Query.requests,List.append_nil]

theorem step_used (j : Fin T.m) (q : T.D.x.Request)
    (h : T.D.used (T.step j) q) : T.D.used T.task q := by
  change q ∈ T.D.log _
  rw [← full_log]
  exact List.mem_flatMap.mpr ⟨j,List.mem_finRange j,h⟩

theorem full_answer : T.cache T.m Finset.univ = T.task.run T.D.x.f := by
  rw [cache,history,last,task,Label.Frontier.solve,Query.run,Query.run_bind,Query.run]

end Board

end GI.Quartic.TableRAM.Primitive.Labelled.Subsets

