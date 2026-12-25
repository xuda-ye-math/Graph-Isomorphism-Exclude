module

public import GIReduce.Query

@[expose] public section

/-!
# Executing a list of subdialogues

Return one answer per occurrence and account for each visit separately.
-/

namespace GI.Query

universe u v w z
variable {Q : Type u} {Reply : Q → Type v} {α : Type w} {I : Type z}
    (work : I → Query Reply α) (f : ∀ q, Reply q)

def visit : List I → Query Reply (List α)
  | [] => .done []
  | i :: is => (work i).bind fun a => (visit is).bind fun l => .done (a :: l)

@[simp] theorem visit_run (is : List I) :
    (visit work is).run f = is.map fun i => (work i).run f := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [visit,run,run_bind,ih,List.map_cons]

theorem visit_count (is : List I) {n : ℕ} (h : ∀ i ∈ is, ((work i).requests f).length ≤ n) :
    ((visit work is).requests f).length ≤ is.length * n := by
  induction is with
  | nil => simp [visit,requests]
  | cons i is ih =>
    simp only [visit,requests,requests_bind,List.append_nil,List.length_append,List.length_cons,
      Nat.succ_mul]
    rw [Nat.add_comm (is.length * n) n]
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih (fun _ he =>
      h _ (List.mem_cons_of_mem i he)))

theorem visit_work (is : List I) {n : ℕ} (h : ∀ i ∈ is, (work i).localCost f ≤ n) :
    (visit work is).localCost f ≤ is.length * n := by
  induction is with
  | nil => simp [visit,localCost]
  | cons i is ih =>
    simp only [visit,localCost_bind,localCost,Nat.add_zero,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm (is.length * n) n]
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih (fun _ he =>
      h _ (List.mem_cons_of_mem i he)))

end GI.Query
