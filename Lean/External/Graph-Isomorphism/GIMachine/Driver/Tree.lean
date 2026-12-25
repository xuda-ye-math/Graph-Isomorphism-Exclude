module

public import GIReduce.Bound.Intersection.Driver

@[expose] public section

/-!
# Counting occurrences below an adaptive request

The order and repetitions of the requested list agree exactly with
the children in the cost tree. These identities let a local machine
bound be lifted to the entire run without changing the input exponent
at each recursion level.
-/

namespace GI.Faithful

universe u v

theorem Batch.finish_nodes {α : Type v} (s : ℕ) (t : Batch α) :
    (t.finish s).tree.nodes = 1 + (t.children.map Tree.nodes).sum := by
  rw [Batch.finish, Tree.nodes, ← Fin.sum_ofFn]
  congr 2
  exact List.ofFn_getElem_eq_map t.children Tree.nodes

namespace Driver

variable {Q : Type u} {L : Layout Q} {Reply : Q → Type v}
    (D : Driver L Reply) (x : Q)

theorem nodes_eq :
    (D.solve x).tree.nodes = 1 +
      (((D.step x).requests (D.service x)).map fun y => (D.solve y.val).tree.nodes).sum := by
  rw [D.solve_eq, Batch.finish_nodes]
  simp only [List.map_map, Function.comp_def]

theorem node_local_le :
    (D.step x).localCost (D.service x) ≤ (D.solve x).tree.cost := by
  rw [D.cost_eq x]
  exact Nat.le_add_right _ _

private theorem term_le {α : Type*} (l : List α) (f : α → ℕ) (x : α) (h : x ∈ l) :
    f x ≤ (l.map f).sum := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_add_right _ _
    exact (ih h).trans (Nat.le_add_left _ _)

theorem child_cost_le (y : L.Child x) (hy : y ∈ (D.step x).requests (D.service x)) :
    (D.solve y.val).tree.cost ≤ (D.solve x).tree.cost := by
  rw [D.cost_eq x]
  exact (term_le _ (fun z : L.Child x => (D.solve z.val).tree.cost) y hy).trans
    (Nat.le_add_left _ _)

theorem charge_nodes (A : ℕ) :
    A + (((D.step x).requests (D.service x)).map fun y =>
      A * (D.solve y.val).tree.nodes).sum = A * (D.solve x).tree.nodes := by
  rw [D.nodes_eq,Nat.mul_add,Nat.mul_one]
  congr 1
  generalize (D.step x).requests (D.service x) = qs
  induction qs with
  | nil => simp
  | cons y qs ih => rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih,Nat.mul_add]

theorem branching_nodes {a b : ℕ} (h : (D.solve x).tree.Branches L.sc.P a b) :
    (D.solve x).tree.nodes ≤ (L.degree x + 2) ^ (1 + 8*(a+b)) := by
  apply (Tree.nodes_le h).trans
  rw [degree_eq,weight,Nat.pow_add,Nat.pow_one,← Nat.mul_assoc]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)

end Driver
end GI.Faithful
