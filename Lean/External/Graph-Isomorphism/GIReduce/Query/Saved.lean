module

public import GIReduce.Query.Collect

@[expose] public section

/-!
# Saving certified, independently chosen replies

The answer at a visit has a witness of validity, without requiring
different visits to agree on a particular representative. The proof
fields can be erased when the saved list is consumed by another query.
-/

namespace GI.Query

universe u v w z
variable {Q : Type u} {Reply : Q → Type v} {α : Type w} {I : Type z}
    (save : ∀ q, Reply q → α) (issue : I → Q)

structure Saved (ids : List I) where
  data : List (I × α)
  keys : data.map Prod.fst = ids
  valid : ∀ z ∈ data, ∃ a, save (issue z.1) a = z.2

namespace Saved

variable {save issue} {is : List I}

def cons (i : I) (a : Reply (issue i)) (r : Saved save issue is) :
    Saved save issue (i :: is) where
  data := (i,save (issue i) a) :: r.data
  keys := by rw [List.map_cons,r.keys]
  valid z hz := by
    rcases List.mem_cons.mp hz with rfl|h
    · exact ⟨a,rfl⟩
    exact r.valid z h

theorem get (r : Saved save issue is) {i : I} (hi : i ∈ is) :
    ∃ a, (i,save (issue i) a) ∈ r.data := by
  rw [← r.keys] at hi
  obtain ⟨⟨i,b⟩,he,rfl⟩ := List.mem_map.mp hi
  obtain ⟨a,ha⟩ := r.valid _ he
  exact ⟨a,by rw [ha]; exact he⟩

theorem length (r : Saved save issue is) : r.data.length = is.length :=
  List.length_map _ |>.symm.trans (congrArg List.length r.keys)

end Saved

def gather : (ids : List I) → Query Reply (Saved save issue ids)
  | [] => .done ⟨[],rfl,fun _ h => False.elim (List.not_mem_nil h)⟩
  | i :: is => .ask (issue i) (fun a => (gather is).bind fun r => .done (r.cons i a))

variable (service : ∀ q, Reply q)

@[simp] theorem gather_run (is : List I) :
    ((gather save issue is).run service).data =
      is.map fun i => (i,save (issue i) (service (issue i))) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [gather,run,run_bind,Saved.cons,ih,List.map_cons]

@[simp] theorem gather_requests (is : List I) :
    (gather save issue is).requests service = is.map issue := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [gather,requests,requests_bind,ih,List.append_nil,List.map_cons]

end GI.Query
