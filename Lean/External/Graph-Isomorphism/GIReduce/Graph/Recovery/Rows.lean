module

public import GIReduce.Graph.Recovery.Trials

@[expose] public section

/-!
# Query inputs built from the original rows

Test adjacency directly on arithmetic labels. Enumerating candidate neighbors
in increasing order eliminates any need for sorting or deduplication.
-/

namespace GI.Recovery.Gadget
open Vertex

variable {n m : ℕ} {G : SimpleGraph (Fin n)} {r : Rows n} (f : Fin m ↪ Fin n)

def linked (j : Fin (m+1)) (x : Fin n) : Bool :=
  (List.finRange m).any fun i => decide (j = i.succ ∧ x = f i)

def adjacent (r : Rows n) : Vertex n m → Vertex n m → Bool
  | base x, base y => decide (y ∈ r x)
  | base x, pin y _ | pin y _, base x => decide (x = y)
  | base x, path j | path j, base x => linked f j x
  | path i, path j => decide (i.val + 1 = j.val ∨ j.val + 1 = i.val)
  | _, _ => false

theorem adjacent_iff (h : Presents r G) (v w : Vertex n m) :
    adjacent f r v w = true ↔ (graph G f).Adj v w := by
  cases v <;> cases w <;> simp [adjacent,linked,graph,Edge,fun x => (h x).2]

def rows (r : Rows n) : Rows (order n m) :=
  fun i => (List.finRange _).filter fun j => adjacent f r (index.symm i) (index.symm j)

theorem presents (h : Presents r G) : Presents (rows f r) (numbered G f) := by
  intro i
  refine ⟨(List.nodup_finRange _).filter _, fun j => ?_⟩
  simp only [rows,List.mem_filter,List.mem_finRange,true_and,adjacent_iff f h]
  rfl

def query (r : Rows n) (i y : Fin n) : Bits :=
  encodeInput (rows (source i) r) (rows (target i y) r)

theorem query_encodes (h : Presents r G) (i y : Fin n) :
    GraphEncoding (numbered G (source i)) (numbered G (target i y)) (query r i y) :=
  ⟨_,_,presents _ h,presents _ h,rfl⟩

theorem query_degree {d : ℕ} (h : Presents r G) (hd : DegreeBound G d) (i y : Fin n) :
    actualDegree (rows (source i) r) (rows (target i y) r) ≤ d + 3 :=
  (actualDegree_le_iff (presents _ h) (presents _ h) _).mpr
    ⟨numbered_degree _ hd,numbered_degree _ hd⟩

end GI.Recovery.Gadget
