module

public import GIReduce.Table.Subset.Intersection
public import GIReduce.Query.Collect

@[expose] public section

/-!
# Materializing the finite set of child answers before solving the product
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed


namespace Prefix
open GI.Tables.Subset
def readSaved {T K : Type} [DecidableEq T] (i : T) : List (T × Result K) → Result K
  | [] => none
  | (j,v) :: tail => if i = j then v else readSaved i tail

theorem readSaved_map {T K : Type} [DecidableEq T] (s : List T) (u : T → Result K)
    (i : T) (hi : i ∈ s) : readSaved i (s.map fun j => (j,u j)) = u i := by
  induction s with
  | nil => contradiction
  | cons j s ih =>
    by_cases he : i = j
    · subst j
      rw [List.map_cons,readSaved,ite_eq_left rfl]
    · rw [List.map_cons,readSaved,ite_eq_right he]
      exact ih ((List.mem_cons.mp hi).resolve_left he)


variable {T K : Type} [DecidableEq T] (s : List T) (u : T → Result K)

def materialize : Query (fun _ : T => Result K) (T → Result K) :=
  (Query.collect (Reply := fun _ : T => Result K) (fun _ v => v) s).bind fun l =>
    .done (fun i => readSaved i l)

theorem materialize_requests :
    (materialize (K := K) s).requests u = s := by
  rw [materialize,Query.requests_bind,Query.requests,Query.collect_requests,List.append_nil]

theorem materialize_run {i : T} (hi : i ∈ s) :
    (materialize s).run u i = u i := by
  rw [materialize,Query.run_bind,Query.collect_run,Query.run]
  exact readSaved_map _ u i hi

end Prefix

end Mixed
end GI.LogSquared.Positions
end

