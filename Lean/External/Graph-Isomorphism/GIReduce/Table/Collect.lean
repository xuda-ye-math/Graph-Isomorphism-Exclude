module

public import GIReduce.Table.Charges

@[expose] public section

/-!
# Tabulating a finite family of queries

Each requested entry is evaluated once per occurrence in the index list.
The resulting array is a function with an explicit default outside that
list. The formulas also hold for a list with duplicates.
-/

namespace GI.Tables.Collect

variable {Q I α : Type} [DecidableEq I] {A : Q → Type} (initial : α)
    (call : I → Query A α) (f : ∀ q, A q)

def fill : List I → Query A (I → α)
  | [] => .done (fun _ => initial)
  | i :: is => (call i).bind fun x =>
    (fill is).bind fun grid => .done (Function.update grid i x)

theorem at_index (is : List I) {i : I} (h : i ∈ is) :
    (fill initial call is).run f i = (call i).run f := by
  induction is with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons j is ih =>
    rw [fill, Query.run_bind, Query.run_bind, Query.run]
    rcases List.mem_cons.mp h with rfl | hi
    · exact Function.update_self _ _ _
    · by_cases he : i = j
      · rw [he, Function.update_self]
      rw [Function.update_of_ne he, ih hi]

theorem requests (is : List I) :
    (fill initial call is).requests f = is.flatMap fun i => (call i).requests f := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [fill, Query.requests_bind, Query.requests_bind, Query.requests, List.append_nil,
      ih, List.flatMap_cons]

theorem localCost (is : List I) :
    (fill initial call is).localCost f = (is.map fun i => (call i).localCost f).sum := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [fill, Query.localCost_bind, Query.localCost_bind, Query.localCost, Nat.add_zero,
      ih, List.map_cons, List.sum_cons]

theorem within {size : Q → ℕ} {b : Query.Limits} (is : List I)
    (h : ∀ i ∈ is, Query.Within size f (call i) b) :
    Query.Within size f (fill initial call is)
      ⟨is.length * b.work, is.length * b.calls, b.bits⟩ := by
  rw [Query.Within, localCost, requests]
  refine ⟨Query.map_sum_le _ _ _ (fun i hi => (h i hi).1),
    Query.flatMap_length_le _ _ _ (fun i hi => (h i hi).2.1), ?_⟩
  intro q hq
  obtain ⟨i, hi, hq⟩ := List.mem_flatMap.mp hq
  exact (h i hi).2.2 q hq

end GI.Tables.Collect
