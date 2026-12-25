module

public import GIReduce.Table.Subset.Intersection

@[expose] public section

/-!
# Computing and saving cells once

The outer algorithm reads a list of completed inner answers. Lookup
at a missing key returns the empty answer. A caller needs to establish
coverage only for keys in its active range.
-/

namespace GI.Tables.Subset

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling

variable {G X : Type*} [Group G] [DecidableEq X]

def lookup (k : X × X) : List ((X × X) × Result G) → Result G
  | [] => none
  | (i,c) :: l => if k = i then c else lookup k l

omit [Group G] in
theorem lookup_map (k : X × X) (l : List (X × X)) (c : X × X → Result G) (h : k ∈ l) :
    lookup k (l.map fun i => (i,c i)) = c k := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    rw [List.map_cons, lookup]
    split
    · rename_i e
      rw [e]
    · rename_i e
      exact ih ((List.mem_cons.mp h).resolve_left e)

variable (work : X × X → Plan G (Result G)) (xs : List X) (f : ∀ q : Pair G, q.Reply)

def saveCell (i : X × X) : Plan G ((X × X) × Result G) :=
  (work i).bind fun u => .done (i,u)

def saveAll : Plan G (Cells G X) :=
  (Query.visit (saveCell work) (xs ×ˢ xs)).bind
    fun l => .done (fun i j => lookup (i,j) l)

theorem read_cell (i j : X) (hi : i ∈ xs) (hj : j ∈ xs) :
    (saveAll work xs).run f i j = (work (i,j)).run f := by
  simp only [saveAll,Query.run_bind,Query.visit_run,saveCell,Query.run]
  exact lookup_map _ _ (fun k => (work k).run f) (List.mem_product.mpr ⟨hi,hj⟩)

theorem save_count {n : ℕ} (h : ∀ p, ((work p).requests f).length ≤ n) :
    ((saveAll work xs).requests f).length ≤ xs.length^2*n := by
  have ht := Query.visit_count (saveCell work) f (xs ×ˢ xs) (n := n) (by
    intro i _
    simpa only [saveCell,Query.requests_bind,Query.requests,List.append_nil] using h i)
  rw [List.length_product,← pow_two] at ht
  rw [saveAll,Query.requests_bind,Query.requests,List.append_nil]
  exact ht

end GI.Tables.Subset
