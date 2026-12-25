module

public import GIMachine.Graph.Rooted.Matrix.Data
public import GIMachine.Graph.Rooted.Formula.Read

@[expose] public section

/-!
# Zero-based field coordinates of the adjacency word

The field preceding a row has offset equal to its row index times
the order. Field indices count unary records, regardless of their
individual bit lengths.
-/

namespace GI.RAM.GraphControl.Rooted

variable {n : ℕ}

private theorem uniform_rows (rows : List (List ℕ)) (h : ∀ r ∈ rows, r.length = n) :
    rows.flatten.length = rows.length*n := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul,h r (by simp),
      ih (fun z hz => h z (List.mem_cons_of_mem _ hz)),Nat.add_comm]

noncomputable def rowValues (G : SimpleGraph (Fin n)) (i : Fin n) :=
  List.ofFn fun j : Fin n => GI.Graph.bit (G.Adj i j)

theorem matrix_fields (G : SimpleGraph (Fin n)) :
    matrix G = fields (List.ofFn (rowValues G)).flatten := by
  simp only [matrix,fields,List.flatMap_def,List.map_flatten,List.map_ofFn,Function.comp_def,
    rowValues]
  rw [List.flatten_flatten,List.map_ofFn]
  rfl

theorem matrix_split (G : SimpleGraph (Fin n)) (i j : Fin n) :
    ∃ (pre : List ℕ) (tail : Bits), pre.length = i.val*n+j.val ∧
      matrix G = fields pre ++ (Codec.nat.put (GI.Graph.bit (G.Adj i j)) ++ tail) := by
  let rows := List.ofFn (rowValues G)
  have hi : i.val < rows.length := by simp [rows]
  have hj : j.val < (rowValues G i).length := by simp [rowValues]
  have hl : (rows.take i.val).flatten.length = i.val*n := by
    rw [uniform_rows _ (n := n) ?_,List.length_take_of_le hi.le]
    intro a ha
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take ha)
    exact List.length_ofFn
  have he := congrArg List.flatten (List.take_append_drop i.val rows)
  rw [List.drop_eq_getElem_cons hi,List.flatten_append,List.flatten_cons,
    show rows[i.val] = rowValues G i by simp [rows]] at he
  obtain ⟨front,rest,hf,hs⟩ := fields_at (rowValues G i) _ hj
  rw [show (rowValues G i)[j.val] = GI.Graph.bit (G.Adj i j) by simp [rowValues]] at hs
  refine ⟨(rows.take i.val).flatten ++ front,rest ++ fields (rows.drop (i.val+1)).flatten,?_,?_⟩
  · rw [List.length_append,hl,hf]
  · rw [matrix_fields,← he]
    simp only [fields,List.flatMap_append,List.append_assoc] at hs ⊢
    rw [hs,List.append_assoc,List.append_assoc]

theorem matrix_field (G : SimpleGraph (Fin n)) (i j : Fin n) :
    Formula.field (matrix G) (i.val*n+j.val) = GI.Graph.bit (G.Adj i j) := by
  obtain ⟨_,_,h,e⟩ := matrix_split G i j
  exact Formula.field_of_eq e h

end GI.RAM.GraphControl.Rooted
