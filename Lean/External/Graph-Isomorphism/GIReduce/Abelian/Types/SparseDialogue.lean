module
public import Mathlib.Tactic.Linarith

public import GIReduce.Abelian.Types.SparseGrid
public import GIReduce.Query

@[expose] public section

/-!
# A sparse dialogue for the principal matrix

Ask for one whole row and choose any success there. Then issue the
remaining square omitting its row and column. For z labels this costs
at most z + (z−1)² comparisons on every sequence of replies.
-/

namespace GI.Abelian.Types.Sparse

open GI.FiniteAlgebra.Transport GI.FiniteAlgebra.Dispatch

variable {G I : Type*} [Group G]

variable [DecidableEq I] (l : List I) (a : I)

abbrev Reply (G : Type*) (_ : I × I) := Cell G

def batch (G : Type*) : List (I × I) → Query (Reply (I := I) G) (Grid G I)
  | [] => .done fun _ _ => none
  | e :: es => .ask e fun z => (batch G es).bind fun M =>
      .done fun i j => if (i,j) = e then z else M i j

variable (A : ∀ t : I × I, Reply G t)

omit [Group G] in
theorem batch_requests (es : List (I × I)) : (batch G es).requests A = es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [batch,Query.requests,Query.requests_bind,ih,List.append_nil]

omit [Group G] in
theorem batch_get (es : List (I × I)) (i j : I) (h : (i,j) ∈ es) :
    (batch G es).run A i j = A (i,j) := by
  induction es with
  | nil => contradiction
  | cons e es ih =>
    simp only [batch,Query.run,Query.run_bind]
    split
    next he => rw [he]
    next he => exact ih ((List.mem_cons.mp h).resolve_left he)

def first := l.map fun j => (a,j)

def rest (b : I) := l.erase a ×ˢ l.erase b

def scan (G : Type*) [Group G] : Query (Reply (I := I) G) (Option (Grid G I)) :=
  (batch G (first l a)).bind fun F =>
    match pick (F a) l with
    | none => .done none
    | some (b,u) => (batch G (rest l a b)).bind fun M =>
        .done (finish l a b u.rep (F a) M)

variable (hf : ∀ i, i ∈ l)

omit [Group G] [DecidableEq I] in
include hf in
theorem first_mem (j : I) : (a,j) ∈ first l a :=
  List.mem_map.mpr ⟨j,hf j,rfl⟩

omit [Group G] in
include hf in
theorem rest_mem (b i j : I) (hi : i ≠ a) (hj : j ≠ b) : (i,j) ∈ rest l a b :=
  List.mem_product.mpr ⟨(List.mem_erase_of_ne hi).mpr (hf i),
    (List.mem_erase_of_ne hj).mpr (hf j)⟩

include hf in
theorem count :
    ((scan l a G).requests A).length ≤ l.length + (l.length - 1) ^ 2 := by
  rw [scan,Query.requests_bind,batch_requests,List.length_append]
  apply Nat.add_le_add
  · exact (List.length_map _).le
  split
  · exact Nat.zero_le _
  next b _ _ =>
    rw [Query.requests_bind,batch_requests,Query.requests,List.append_nil,
      rest,List.length_product,List.length_erase_of_mem (hf a),
      List.length_erase_of_mem (hf b),sq]

include hf in
theorem spare (h : 2 ≤ l.length) :
    ((scan l a G).requests A).length + 1 ≤ l.length ^ 2 := by
  refine (Nat.add_le_add_right (count l a A hf) 1).trans ?_
  obtain ⟨n,he⟩ := Nat.exists_eq_add_of_le h
  rw [he,show 2+n-1 = n+1 by omega]
  nlinarith

end GI.Abelian.Types.Sparse
