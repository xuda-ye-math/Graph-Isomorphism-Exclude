module

public import GIMachine.Graph.Controller.Matrix

@[expose] public section

/-!
# Reading the meaning of every matrix bit

A row occupies exactly n bits. The coordinate of a pair (i,j)
is i*n + j with zero-based indices.
-/

namespace GI.RAM.GraphControl

open GI.Graph.Search

variable {n : ℕ} {r : Rows n} {G : SimpleGraph (Fin n)}

theorem flatten_length (xs : List Bits) (h : ∀ x ∈ xs, x.length = n) :
    xs.flatten.length = xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul,
      h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), Nat.add_comm]

theorem row_lengths (r : Rows n) :
    ∀ x ∈ List.ofFn (componentRow r), x.length = n := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact List.length_ofFn

theorem componentMatrix_length (r : Rows n) : (componentMatrix r).length = n*n := by
  rw [componentMatrix, flatten_length _ (row_lengths r), List.length_ofFn]

theorem componentMatrix_row (r : Rows n) (i : Fin n) :
    ∃ front tail : Bits, front.length = i.val*n ∧
      componentMatrix r = front ++ (componentRow r i ++ tail) := by
  let xs := List.ofFn (componentRow r)
  have hi : i.val < xs.length := by simp [xs]
  refine ⟨(xs.take i.val).flatten, (xs.drop (i.val+1)).flatten, ?_, ?_⟩
  · rw [flatten_length (n := n) _ (fun x hx => row_lengths r x (List.mem_of_mem_take hx)),
      List.length_take_of_le hi.le]
  · have e := congrArg List.flatten (List.take_append_drop i.val xs)
    rw [List.drop_eq_getElem_cons hi, List.flatten_append, List.flatten_cons] at e
    simpa [componentMatrix, xs] using e.symm

theorem componentMatrix_bit (r : Rows n) (i j : Fin n) :
    ((componentMatrix r).drop (i.val*n + j.val)).headD false = marks r i n j := by
  obtain ⟨front,tail,hlen,h⟩ := componentMatrix_row r i
  rw [h, ← hlen, ← List.drop_drop, List.drop_left,
    List.drop_append_of_le_length (by simp [componentRow])]
  unfold componentRow
  rw [List.drop_eq_getElem_cons (by simp)]
  simp

theorem componentMatrix_iff (hr : Presents r G) (i j : Fin n) :
    ((componentMatrix r).drop (i.val*n + j.val)).headD false = true ↔
      G.connectedComponentMk i = G.connectedComponentMk j := by
  rw [componentMatrix_bit, component_eq hr, eq_comm]

end GI.RAM.GraphControl
