module

public import GITheory.Graph.Filter
public import GIModel.Encoding

@[expose] public section

/-!
# Adjacency words for the rooted trial

Each row lists one unary value per vertex, in the original vertex order.
The trial already knows the order of the graph, so neither the matrix
nor the individual rows need a length field.
-/

namespace GI.RAM.GraphControl.Rooted

variable {n : ℕ}

noncomputable def matrix (G : SimpleGraph (Fin n)) : Bits :=
  (List.ofFn fun i : Fin n =>
    (List.ofFn fun j : Fin n => Codec.nat.put (GI.Graph.bit (G.Adj i j))).flatten).flatten

private theorem bound (f : Fin n → Bits) (k : ℕ) (h : ∀ i, (f i).length ≤ k) :
    (List.ofFn f).flatten.length ≤ k*n := by
  suffices ∀ as : List Bits, (∀ a ∈ as, a.length ≤ k) → as.flatten.length ≤ k*as.length by
    conv_rhs => rw [← List.length_ofFn (f := f)]
    apply this
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact h i
  intro as hs
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add (ih (fun b hb => hs b (List.mem_cons_of_mem _ hb))) (hs a (by simp))

theorem matrix_length (G : SimpleGraph (Fin n)) : (matrix G).length ≤ 2*n*n := by
  apply bound
  intro i
  apply bound
  intro j
  rw [Codec.nat_length]
  unfold GI.Graph.bit
  split <;> decide

end GI.RAM.GraphControl.Rooted
