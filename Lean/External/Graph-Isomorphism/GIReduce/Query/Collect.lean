module

public import GIReduce.Query.Substitute

@[expose] public section

/-!
# Saving a complete list of replies

Project the replies to a common output type and retain the issued
question next to each projected answer. The order and multiplicities
of the requests are exact for every valid service.
-/

namespace GI.Query

universe u v w
variable {Q : Type u} {Reply : Q → Type v} {α : Type w}
    (save : ∀ q, Reply q → α) (service : ∀ q, Reply q)

def collect : List Q → Query Reply (List (Q × α))
  | [] => .done []
  | q :: qs => .ask q fun y => (collect qs).bind fun l => .done ((q,save q y) :: l)

@[simp] theorem collect_run (qs : List Q) : (collect save qs).run service =
    qs.map fun q => (q,save q (service q)) := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [collect,run,run_bind,ih,List.map_cons]

@[simp] theorem collect_requests (qs : List Q) :
    (collect save qs).requests service = qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [collect,requests,requests_bind,ih,List.append_nil]

theorem collect_correct {p : Q → α → Prop} (h : ∀ q y, p q (save q y))
    (qs : List Q) : ∀ a ∈ (collect save qs).run service, a.1 ∈ qs ∧ p a.1 a.2 := by
  rw [collect_run]
  intro a ha
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
  exact ⟨hq,h q _⟩

variable {I : Type*} (issue : I → Q)

def collectAt (is : List I) : Query Reply (List (I × α)) :=
  (collect (Reply := fun i => Reply (issue i)) (fun i => save (issue i)) is).substitute
    (fun i => request (issue i))

@[simp] theorem collectAt_run (is : List I) : (collectAt save issue is).run service =
    is.map fun i => (i,save (issue i) (service (issue i))) := by
  rw [collectAt,run_substitute,collect_run]
  rfl

@[simp] theorem collectAt_requests (is : List I) :
    (collectAt save issue is).requests service = is.map issue := by
  rw [collectAt,requests_substitute,collect_requests]
  induction is with
  | nil => rfl
  | cons i is ih => rw [List.flatMap_cons,requests_request,ih]; rfl

end GI.Query
