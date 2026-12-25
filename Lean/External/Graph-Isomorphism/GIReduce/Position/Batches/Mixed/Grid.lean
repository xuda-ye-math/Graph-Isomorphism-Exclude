module

public import GIReduce.Table.Subset.Cache
public import GIReduce.Query.Bounds
public import GIReduce.Query.Collect

@[expose] public section

/-!
# Saving cells with source-dependent requests

A source row determines its own vector space and projected group.
The dependent sum records this row for every request. Each table cell
is evaluated once and the outer solver reads the saved generator lists.
-/

namespace GI.Position.Batches.Mixed.Grid

open Tables.Subset

variable {I L : Type*} [DecidableEq I] {Q : I → Type*}
  (Reply : ∀ i, Q i → Type*)

abbrev Tagged (z : Σ i, Q i) := Reply z.1 z.2

variable {Reply} (ids : List I) (work : ∀ i, I → Query (Reply i) (Result L))
  (f : ∀ q, Tagged Reply q)

def atCell (u : I × I) : Query (Tagged Reply) (Result L) :=
  (work u.1 u.2).substitute fun q => Query.request ⟨u.1,q⟩

def grid : Query (Tagged Reply) (Cells L I) :=
  ((Query.collect (Reply := fun _ : I × I => Result L) (fun _ c => c)
    (ids ×ˢ ids)).substitute (atCell work)).bind fun saved =>
      .done fun i j => lookup (i,j) saved

def row (i : I) (q : Q i) : Reply i q := f ⟨i,q⟩

theorem read (i j : I) (hi : i ∈ ids) (hj : j ∈ ids) :
    (grid ids work).run f i j = (work i j).run (row f i) := by
  rw [grid,Query.run_bind,Query.run_substitute,Query.collect_run,Query.run,
    lookup_map _ _ _ (List.mem_product.mpr ⟨hi,hj⟩)]
  change (atCell work (i,j)).run f = _
  rw [atCell,Query.run_substitute]
  rfl

omit [DecidableEq I] in
theorem atCell_requests (u : I × I) :
    (atCell work u).requests f =
      ((work u.1 u.2).requests (row f u.1)).map (Sigma.mk u.1) := by
  rw [atCell,Query.requests_substitute,List.map_eq_flatMap]
  rfl

theorem trace :
    (grid ids work).requests f =
      (ids ×ˢ ids).flatMap fun u =>
        ((work u.1 u.2).requests (row f u.1)).map (Sigma.mk u.1) := by
  rw [grid,Query.requests_bind,Query.requests_substitute,Query.collect_requests,
    Query.requests,List.append_nil]
  simp only [atCell_requests]

theorem count {k : ℕ}
    (h : ∀ i j, ((work i j).requests (row f i)).length ≤ k) :
    ((grid ids work).requests f).length ≤ ids.length^2 * k := by
  rw [trace,pow_two,← List.length_product]
  apply Query.flatMap_length_le
  intro u _
  rw [List.length_map]
  exact h _ _

variable {Y : I → Type*} (pick : ∀ i, Q i → Option (Y i))

def collect (z : Σ i, Q i) : Option (Σ i, Y i) := (pick z.1 z.2).map (Sigma.mk z.1)

theorem selected {k : ℕ}
    (h : ∀ i j, (((work i j).requests (row f i)).filterMap (pick i)).length ≤ k) :
    (((grid ids work).requests f).filterMap (collect pick)).length ≤ ids.length^2 * k := by
  rw [trace,List.filterMap_flatMap,pow_two,← List.length_product]
  apply Query.flatMap_length_le
  rintro ⟨i,j⟩ _
  rw [List.filterMap_map]
  change (List.filterMap (fun q => (pick i q).map (Sigma.mk i))
    ((work i j).requests (row f i))).length ≤ k
  rw [← List.map_filterMap,List.length_map]
  exact h _ _

end GI.Position.Batches.Mixed.Grid
